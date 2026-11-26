"""
Trackly Render Free Tier Headless Browser Worker (512MB RAM Tuned).
- Launches a temporary Playwright Chromium instance on-demand per request and closes it immediately after capture.
- Strict Semaphore(1) lock prevents OOM crashes on Render Free Tier (512MB RAM / 0.1 CPU).
- Auth via Bearer token (`RENDER_WORKER_API` env var).
- Zero-Egress Direct Upload Mode: Uploads compressed JPEG directly to Cloudflare Worker B2 Gateway
  (`CF_B2_WORKER_URL` + `CF_B2_API_TOKEN`) so Trackly uses ZERO image bandwidth, or returns base64 JPEG on demand.
- `/health` returns 15-byte JSON for cron-job.org 10-min keepalive.
"""
import asyncio
import base64
import hashlib
import os
import time
from datetime import datetime, timezone
from typing import Any, Dict, List, Optional
from urllib.parse import urlparse

import httpx
from fastapi import FastAPI, Header, HTTPException
from fastapi.responses import JSONResponse
from playwright.async_api import async_playwright

app = FastAPI(title="Trackly Render Browser Worker", docs_url=None, redoc_url=None, openapi_url=None)

RENDER_WORKER_API = (os.getenv("RENDER_WORKER_API") or "").strip()
CF_B2_WORKER_URL = (os.getenv("CF_B2_WORKER_URL") or "").strip().rstrip("/")
CF_B2_API_TOKEN = (os.getenv("CF_B2_API_TOKEN") or "").strip()

_BROWSER_LOCK = asyncio.Semaphore(1)
_STATS = {"captures_ok": 0, "captures_err": 0, "started_at": datetime.now(timezone.utc).isoformat()}

LOW_MEM_CHROMIUM_ARGS = [
    "--no-sandbox",
    "--disable-setuid-sandbox",
    "--disable-dev-shm-usage",
    "--disable-gpu",
    "--disable-software-rasterizer",
    "--disable-extensions",
    "--disable-background-networking",
    "--disable-default-apps",
    "--disable-sync",
    "--disable-translate",
    "--metrics-recording-only",
    "--mute-audio",
    "--no-first-run",
    "--renderer-process-limit=1",
    "--js-flags=--max-old-space-size=192",
]

EAGER_IMG_JS = """
async () => {
  try {
    document.querySelectorAll('img').forEach(img => {
      img.loading = 'eager';
      const ds = img.getAttribute('data-src') || img.getAttribute('data-lazy-src') || img.getAttribute('data-original');
      if (ds && (!img.src || img.src.startsWith('data:image') || img.src.includes('placeholder'))) {
        img.src = ds;
      }
    });
    const h = Math.min(document.body.scrollHeight || 2000, 12000);
    for (let y = 0; y <= h; y += 1200) {
      window.scrollTo(0, y);
      await new Promise(r => setTimeout(r, 60));
    }
    window.scrollTo(0, 0);
    await new Promise(r => setTimeout(r, 250));
  } catch (e) {}
}
"""


def _check_auth(auth_header: Optional[str]):
    if not RENDER_WORKER_API:
        return
    token = (auth_header or "").replace("Bearer ", "").replace("bearer ", "").strip()
    if token != RENDER_WORKER_API:
        raise HTTPException(status_code=401, detail="Invalid RENDER_WORKER_API token")


def _validate_url(url: str) -> str:
    u = (url or "").strip()
    if not u.startswith(("http://", "https://")):
        raise HTTPException(status_code=400, detail="Only http/https URLs allowed")
    p = urlparse(u)
    host = (p.hostname or "").lower()
    if host in ("localhost", "127.0.0.1", "0.0.0.0", "::1") or host.startswith(("10.", "192.168.", "169.254.")):
        raise HTTPException(status_code=400, detail="Private/local URLs blocked")
    return u


async def _upload_to_cf_b2(img_bytes: bytes, cf_url: str, cf_tok: str) -> str:
    if not (cf_url and cf_tok and img_bytes):
        return ""
    sha1_hex = hashlib.sha1(img_bytes).hexdigest()
    stamp = datetime.now(timezone.utc).strftime("%Y%m%d-%H%M%S")
    fname = f"snapshots/RW-{stamp}-{sha1_hex[:10]}.jpg"
    try:
        async with httpx.AsyncClient(timeout=20.0) as client:
            resp = await client.post(
                f"{cf_url.rstrip('/')}/api/upload",
                headers={
                    "Authorization": f"Bearer {cf_tok}",
                    "X-B2-Account": "a",
                    "X-File-Name": fname,
                    "Content-Type": "image/jpeg",
                },
                content=img_bytes,
            )
            if resp.status_code == 200:
                return str(resp.json().get("url") or "")
    except Exception:
        pass
    return ""


@app.get("/health")
async def health():
    return JSONResponse({"ok": True})


@app.get("/api/stats")
async def stats(authorization: Optional[str] = Header(default=None)):
    _check_auth(authorization)
    return _STATS


@app.post("/api/capture")
async def capture(payload: Dict[str, Any], authorization: Optional[str] = Header(default=None)):
    _check_auth(authorization)
    url = _validate_url(str(payload.get("url") or ""))
    viewport_mode = str(payload.get("viewport") or ("mobile" if payload.get("mobile", True) else "desktop")).strip().lower()
    if viewport_mode not in ("mobile", "tablet", "desktop"):
        viewport_mode = "mobile"
    mobile = viewport_mode == "mobile"
    full_page = bool(payload.get("full_page", True))
    wait_ms = max(400, min(6000, int(payload.get("wait_ms") or 1500)))
    disable_js = bool(payload.get("disable_js", False))
    block_ads = bool(payload.get("block_ads", True))
    quality = max(40, min(90, int(payload.get("quality") or 70)))
    return_base64 = bool(payload.get("return_base64", False))
    cf_url = str(payload.get("cf_b2_worker_url") or CF_B2_WORKER_URL).strip()
    cf_tok = str(payload.get("cf_b2_api_token") or CF_B2_API_TOKEN).strip()
    cookie_str = str(payload.get("cookies") or "").strip()

    t0 = time.time()
    async with _BROWSER_LOCK:
        try:
            async with async_playwright() as p:
                browser = await p.chromium.launch(headless=True, args=LOW_MEM_CHROMIUM_ARGS)
                try:
                    vw, vh = (390, 844) if viewport_mode == "mobile" else ((768, 1024) if viewport_mode == "tablet" else (1280, 800))
                    context = await browser.new_context(
                        viewport={"width": vw, "height": vh},
                        is_mobile=mobile,
                        has_touch=mobile,
                        java_script_enabled=not disable_js,
                        user_agent=(
                            "Mozilla/5.0 (iPhone; CPU iPhone OS 17_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Mobile/15E148 Safari/604.1"
                            if mobile
                            else "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36"
                        ),
                    )
                    if cookie_str:
                        parsed = urlparse(url)
                        cookie_objs = []
                        for part in cookie_str.split(";"):
                            if "=" in part:
                                k, v = part.split("=", 1)
                                cookie_objs.append({"name": k.strip(), "value": v.strip(), "domain": parsed.hostname, "path": "/"})
                        if cookie_objs:
                            await context.add_cookies(cookie_objs[:30])

                    page = await context.new_page()
                    if block_ads:
                        await page.route(
                            "**/*",
                            lambda route: route.abort()
                            if any(bad in route.request.url.lower() for bad in ("doubleclick", "googlesyndication", "adservice", "analytics", "facebook.net/en_us/fbevents", "popads", "propellerads"))
                            or route.request.resource_type in ("media", "font")
                            else route.continue_(),
                        )

                    resp = await page.goto(url, wait_until="domcontentloaded", timeout=22000)
                    await page.wait_for_timeout(wait_ms)
                    if not disable_js:
                        await page.evaluate(EAGER_IMG_JS)

                    title = (await page.title()) or ""
                    text = await page.evaluate("() => (document.body && document.body.innerText) ? document.body.innerText : ''")
                    img_bytes = await page.screenshot(type="jpeg", quality=quality, full_page=full_page)
                    http_status = resp.status if resp else 200
                    final_url = page.url
                finally:
                    await browser.close()

            screenshot_url = await _upload_to_cf_b2(img_bytes, cf_url, cf_tok)
            _STATS["captures_ok"] += 1
            out: Dict[str, Any] = {
                "ok": True,
                "url": final_url,
                "title": title[:160],
                "http_status": http_status,
                "screenshot_url": screenshot_url,
                "image_bytes_size": len(img_bytes),
                "text": (text or "")[:15000],
                "latency_ms": int((time.time() - t0) * 1000),
            }
            if return_base64 or not screenshot_url:
                out["image_base64"] = base64.b64encode(img_bytes).decode("ascii")
            return out
        except Exception as exc:
            _STATS["captures_err"] += 1
            raise HTTPException(status_code=502, detail=f"Capture failed: {exc}")
