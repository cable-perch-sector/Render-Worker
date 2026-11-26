"""
Trackly Render Free Tier Headless Browser Worker v5 (512MB RAM Tuned).
- Launches a temporary Playwright Chromium instance on-demand per request and closes it immediately after capture.
- Strict Semaphore(1) lock prevents OOM crashes on Render Free Tier (512MB RAM / 0.1 CPU).
- Auth via Bearer token (`RENDER_WORKER_API` env var).
- Bulletproof Cookie Vault Injection: accepts both structured `cookie_objects` (Playwright format) and `cookies` header strings,
  auto-normalizes wildcard root domains (`.x.com`, `.instagram.com`, `.youtube.com`, etc.), sets `secure=True` on HTTPS,
  and mirrors `.twitter.com` <-> `.x.com` so authenticated SPAs render cleanly without blank white screens.
- Anti-White-Page Stealth Engine: Android Chrome Mobile UA (matching Chromium engine), `navigator.webdriver` stealth patch,
  and Smart SPA Hydration Wait Loop so X.com / Instagram / Reddit / YouTube / LinkedIn fully paint before capture.
- Surgical QR Code, Telegram Popup & Overlay Cleaner (HDHub4u & general sites).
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
    "--disable-blink-features=AutomationControlled",
    "--metrics-recording-only",
    "--mute-audio",
    "--no-first-run",
    "--renderer-process-limit=1",
    "--js-flags=--max-old-space-size=192",
]

STEALTH_INIT_JS = """
(() => {
  try {
    Object.defineProperty(navigator, 'webdriver', { get: () => undefined });
    Object.defineProperty(navigator, 'languages', { get: () => ['en-US', 'en'] });
    Object.defineProperty(navigator, 'plugins', { get: () => [1, 2, 3, 4, 5] });
    if (!window.chrome) window.chrome = { runtime: {} };
  } catch (e) {}
})();
"""

CLEAN_OVERLAYS_AND_QR_JS = """
() => {
  try {
    // 1. Click obvious popup/modal close buttons
    const closeSelectors = [
      'button[aria-label*="close" i]', 'button[aria-label*="dismiss" i]',
      '.modal-close', '.popup-close', '.close-popup', '.close-modal',
      '[class*="close-btn" i]', '[id*="close-popup" i]', '[id*="close-modal" i]'
    ];
    closeSelectors.forEach(sel => {
      document.querySelectorAll(sel).forEach(el => {
        try {
          const st = window.getComputedStyle(el);
          if (st.display !== 'none' && st.visibility !== 'hidden') el.click();
        } catch (e) {}
      });
    });

    // 2. Remove QR code images/canvases/widgets & Telegram/App promo popups (HDHub4u & general)
    const qrRe = /(qrcode|qr[-_]?code|chart\\.googleapis\\.com\\/chart\\?.*cht=qr|api\\.qrserver\\.com|quickchart\\.io\\/qr|goqr\\.me|scan\\s*qr|scan\\s*to\\s*join|join\\s*(our\\s*)?telegram|t\\.me\\/|download\\s*app\\s*qr)/i;
    document.querySelectorAll('img, svg, canvas, iframe').forEach(el => {
      const attrs = [
        el.getAttribute('src') || '',
        el.getAttribute('data-src') || '',
        el.getAttribute('alt') || '',
        el.getAttribute('title') || '',
        el.id || '',
        typeof el.className === 'string' ? el.className : ''
      ].join(' ');
      if (qrRe.test(attrs)) {
        const box = el.closest('[class*="modal" i],[class*="popup" i],[class*="overlay" i],[class*="qr" i],[id*="qr" i],[class*="telegram" i],[class*="banner" i]') || el;
        box.style.setProperty('display', 'none', 'important');
        box.style.setProperty('visibility', 'hidden', 'important');
        box.style.setProperty('opacity', '0', 'important');
      }
    });

    // 3. Hide floating/fixed QR, Telegram, Cookie, Adblock & Promo overlays without breaking top navbars
    const overlayRe = /(qr[-_ ]?code|scan\\s*qr|join\\s*telegram|t\\.me\\/|cookie[-_ ]?(banner|consent|notice)|onetrust|fc-consent|adblock|disable\\s*adblock|popup[-_ ]?overlay|modal[-_ ]?backdrop)/i;
    const vw = window.innerWidth || 390;
    const vh = window.innerHeight || 844;
    document.querySelectorAll('div, section, aside, dialog').forEach(el => {
      if (el.tagName === 'HEADER' || el.tagName === 'NAV' || el.closest('header, nav')) return;
      const st = window.getComputedStyle(el);
      const pos = st.position;
      const z = parseInt(st.zIndex || '0', 10) || 0;
      const idCls = (el.id || '') + ' ' + (typeof el.className === 'string' ? el.className : '');
      const txt = (el.innerText || '').slice(0, 300);

      if ((pos === 'fixed' || pos === 'sticky' || pos === 'absolute') && z >= 50) {
        if (overlayRe.test(idCls) || overlayRe.test(txt)) {
          el.style.setProperty('display', 'none', 'important');
          el.style.setProperty('pointer-events', 'none', 'important');
          return;
        }
        // Full-screen translucent backdrop/modal blocking the page
        const rect = el.getBoundingClientRect();
        if (pos === 'fixed' && z >= 999 && rect.width >= vw * 0.85 && rect.height >= vh * 0.65) {
          if (el.querySelector('img[src*="qr" i], canvas, a[href*="t.me"], [class*="qr" i], [class*="popup" i], [class*="modal" i]') || overlayRe.test(txt)) {
            el.style.setProperty('display', 'none', 'important');
          }
        }
      }
    });

    // 4. Unlock body scroll if a dismissed modal locked it
    document.documentElement.style.setProperty('overflow', 'auto', 'important');
    if (document.body) {
      document.body.style.setProperty('overflow', 'auto', 'important');
      document.body.classList.remove('modal-open', 'no-scroll', 'overflow-hidden');
    }
  } catch (e) {}
}
"""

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


def _root_cookie_domain(host: str) -> str:
    h = (host or "").strip().lower().lstrip(".")
    parts = [p for p in h.split(".") if p]
    if len(parts) <= 2:
        return f".{h}" if h else ""
    # Handle common 2-level TLDs like co.in, co.uk, com.au
    if len(parts) >= 3 and parts[-2] in ("co", "com", "org", "net", "gov", "ac") and len(parts[-1]) == 2:
        return "." + ".".join(parts[-3:])
    return "." + ".".join(parts[-2:])


def _normalize_same_site(val: Any) -> str:
    s = str(val or "").strip().lower()
    if s in ("strict",):
        return "Strict"
    if s in ("none", "no_restriction"):
        return "None"
    return "Lax"


def _build_playwright_cookies(url: str, cookie_objects: Any, cookie_str: str) -> List[Dict[str, Any]]:
    parsed = urlparse(url)
    host = (parsed.hostname or "").lower()
    is_https = parsed.scheme == "https"
    root_dom = _root_cookie_domain(host) or host
    out: List[Dict[str, Any]] = []
    seen = set()

    def _add_one(name: str, value: str, domain: str = "", path: str = "/", secure: Optional[bool] = None, http_only: bool = False, same_site: str = "Lax"):
        n = (name or "").strip()
        v = str(value if value is not None else "").strip()
        if not n or any(ch in n for ch in (" ", "\t", "\r", "\n", ";", "=")):
            return
        dom = (domain or "").strip().lower() or root_dom
        if not dom.startswith(".") and "." in dom and not n.startswith("__Host-"):
            dom = "." + dom
        if n.startswith("__Host-"):
            dom = host
            path = "/"
            secure = True
        sec = True if (secure is True or is_https or n.startswith("__Secure-")) else False
        ss = _normalize_same_site(same_site)
        if ss == "None":
            sec = True
        key = (n, dom, path)
        if key in seen:
            return
        seen.add(key)
        out.append({
            "name": n,
            "value": v,
            "domain": dom,
            "path": path or "/",
            "secure": sec,
            "httpOnly": bool(http_only),
            "sameSite": ss,
        })

    if isinstance(cookie_objects, list) and cookie_objects:
        for item in cookie_objects:
            if not isinstance(item, dict) or not item.get("name"):
                continue
            dom = str(item.get("domain") or "").strip()
            _add_one(
                name=str(item.get("name") or ""),
                value=str(item.get("value") or ""),
                domain=dom,
                path=str(item.get("path") or "/"),
                secure=item.get("secure"),
                http_only=bool(item.get("httpOnly", False)),
                same_site=str(item.get("sameSite") or "Lax"),
            )
            # Mirror X <-> Twitter cookies seamlessly
            if dom.lstrip(".").endswith("twitter.com") and host.endswith("x.com"):
                _add_one(str(item.get("name") or ""), str(item.get("value") or ""), ".x.com", str(item.get("path") or "/"), True, bool(item.get("httpOnly", False)), str(item.get("sameSite") or "Lax"))
            elif dom.lstrip(".").endswith("x.com") and host.endswith("twitter.com"):
                _add_one(str(item.get("name") or ""), str(item.get("value") or ""), ".twitter.com", str(item.get("path") or "/"), True, bool(item.get("httpOnly", False)), str(item.get("sameSite") or "Lax"))
    elif cookie_str:
        for part in cookie_str.split(";"):
            if "=" in part:
                k, v = part.split("=", 1)
                _add_one(k.strip(), v.strip(), root_dom, "/", is_https, False, "Lax")
                if host.endswith("x.com"):
                    _add_one(k.strip(), v.strip(), ".twitter.com", "/", True, False, "Lax")

    return out[:60]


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
    disable_js = bool(payload.get("disable_js", False))
    block_ads = bool(payload.get("block_ads", True))
    quality = max(40, min(90, int(payload.get("quality") or 70)))
    return_base64 = bool(payload.get("return_base64", False))
    cf_url = str(payload.get("cf_b2_worker_url") or CF_B2_WORKER_URL).strip()
    cf_tok = str(payload.get("cf_b2_api_token") or CF_B2_API_TOKEN).strip()
    cookie_str = str(payload.get("cookies") or "").strip()
    cookie_objects = payload.get("cookie_objects")
    has_cookies = bool(cookie_str or (isinstance(cookie_objects, list) and len(cookie_objects) > 0))
    is_spa = bool(payload.get("is_spa_or_cookie", False)) or has_cookies or any(
        d in url.lower() for d in ("x.com", "twitter.com", "instagram.com", "threads.net", "reddit.com", "youtube.com", "tiktok.com", "linkedin.com", "facebook.com")
    )
    default_wait = 4500 if is_spa else 1600
    wait_ms = max(500, min(8500, int(payload.get("wait_ms") or default_wait)))

    t0 = time.time()
    async with _BROWSER_LOCK:
        try:
            async with async_playwright() as p:
                browser = await p.chromium.launch(headless=True, args=LOW_MEM_CHROMIUM_ARGS)
                try:
                    vw, vh = (390, 844) if viewport_mode == "mobile" else ((768, 1024) if viewport_mode == "tablet" else (1280, 800))
                    # Use Android Chrome Mobile UA inside Chromium (never iPhone Safari UA which causes white-screen JS crashes on X/IG!)
                    ua = (
                        "Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.6478.122 Mobile Safari/537.36"
                        if mobile
                        else "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.6478.122 Safari/537.36"
                    )
                    context = await browser.new_context(
                        viewport={"width": vw, "height": vh},
                        is_mobile=mobile,
                        has_touch=mobile,
                        java_script_enabled=not disable_js,
                        user_agent=ua,
                        locale="en-US",
                    )
                    await context.add_init_script(STEALTH_INIT_JS)

                    pw_cookies = _build_playwright_cookies(url, cookie_objects, cookie_str)
                    if pw_cookies:
                        try:
                            await context.add_cookies(pw_cookies)
                        except Exception:
                            for ck in pw_cookies:
                                try:
                                    await context.add_cookies([ck])
                                except Exception:
                                    pass

                    page = await context.new_page()
                    if block_ads:
                        await page.route(
                            "**/*",
                            lambda route: route.abort()
                            if any(bad in route.request.url.lower() for bad in (
                                "doubleclick", "googlesyndication", "adservice", "popads", "propellerads",
                                "chart.googleapis.com/chart?cht=qr", "api.qrserver.com/v1/create-qr-code",
                                "quickchart.io/qr"
                            ))
                            or route.request.resource_type == "media"
                            else route.continue_(),
                        )

                    resp = await page.goto(url, wait_until="domcontentloaded", timeout=28000)

                    # Smart SPA Hydration Wait Loop: never screenshot an unhydrated white <div id="react-root">!
                    elapsed_wait = 0
                    step_ms = 450
                    min_wait = 1800 if is_spa else 800
                    while elapsed_wait < wait_ms:
                        await page.wait_for_timeout(step_ms)
                        elapsed_wait += step_ms
                        if elapsed_wait >= min_wait:
                            try:
                                ready_len = await page.evaluate(
                                    "() => ((document.body && document.body.innerText) ? document.body.innerText.trim().length : 0)"
                                )
                                if ready_len >= 120:
                                    break
                            except Exception:
                                pass

                    if not disable_js:
                        await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                        await page.evaluate(EAGER_IMG_JS)
                        await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)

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
                "cookies_injected": len(pw_cookies),
            }
            if return_base64 or not screenshot_url:
                out["image_base64"] = base64.b64encode(img_bytes).decode("ascii")
            return out
        except Exception as exc:
            _STATS["captures_err"] += 1
            raise HTTPException(status_code=502, detail=f"Capture failed: {exc}")
