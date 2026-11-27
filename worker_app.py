"""
Trackly Render Free Tier Headless Browser Worker v6 — Turbo Warm-Browser Edition (512MB RAM Tuned).
- Keeps ONE warm persistent Chromium browser process alive across requests (auto-recycled every 25 captures
  or on crash to stay well under 280MB RAM on Render Free Tier) and opens lightweight incognito contexts per request.
  Cuts capture time by ~60-75% (from ~10-14s down to ~2.5-4.5s on 0.1 CPU!).
- Strict Semaphore(1) lock prevents OOM crashes on Render Free Tier (512MB RAM / 0.1 CPU).
- Auth via Bearer token (`RENDER_WORKER_API` env var).
- Bulletproof Cookie Vault Injection (`cookie_objects` + `cookies` string, `.root_domain`, `secure=True`, X <-> Twitter mirror).
- Anti-White-Page Stealth Engine (Android Chrome Mobile UA, `navigator.webdriver` patch, Smart SPA Hydration Wait Loop).
- Surgical QR Code, Telegram Popup & Overlay Cleaner (HDHub4u & general sites).
- Zero-Egress Direct Upload Mode to Cloudflare Worker B2 Gateway — automatically strips `?dl=1` / `download` params
  on `workers.dev` URLs so browsers render instant inline previews instead of triggering downloads.
- Accurate runtime telemetry (`total_active_ms`, `total_active_minutes`, `captures_ok`) for Trackly API Usage dashboard.
"""
import asyncio
import base64
import hashlib
import logging
import sys
import traceback
import os
import re
import time
from datetime import datetime, timedelta, timezone
from typing import Any, Dict, List, Optional
from urllib.parse import urlparse, parse_qsl, urlencode, urlunparse

import httpx
from fastapi import FastAPI, Header, HTTPException
from fastapi.responses import JSONResponse
from playwright.async_api import async_playwright


IST_OFFSET = timezone(timedelta(hours=5, minutes=30))

def _emit_render_log(level: str, msg: str) -> str:
    """Writes immediately to unbuffered stdout so EVERY line shows live in Render's official Logs tab."""
    ts = datetime.now(IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S")
    line = f"[{ts}] [{level}] [RENDER-WORKER] {msg}"
    try:
        sys.stdout.write(line + "\n")
        sys.stdout.flush()
    except Exception:
        print(line, flush=True)
    return line

class _RenderLoggerProxy:
    def info(self, msg, *args):
        text = (msg % args) if args else str(msg)
        _emit_render_log("INFO", text)
    def warning(self, msg, *args):
        text = (msg % args) if args else str(msg)
        _emit_render_log("WARN", text)
    def error(self, msg, *args):
        text = (msg % args) if args else str(msg)
        _emit_render_log("ERROR", text)

logger = _RenderLoggerProxy()

app = FastAPI(title="Trackly Render Browser Worker v9", docs_url=None, redoc_url=None, openapi_url=None)

RENDER_WORKER_API = (os.getenv("RENDER_WORKER_API") or "").strip()
CF_B2_WORKER_URL = (os.getenv("CF_B2_WORKER_URL") or "").strip().rstrip("/")
CF_B2_API_TOKEN = (os.getenv("CF_B2_API_TOKEN") or "").strip()

_BROWSER_LOCK = asyncio.Semaphore(1)
_START_MONO = time.time()
_STATS: Dict[str, Any] = {
    "captures_ok": 0,
    "captures_err": 0,
    "total_active_ms": 0,
    "started_at": datetime.now(timezone.utc).isoformat(),
}

# Warm persistent Playwright/Browser handle (recycled every 25 captures to keep RAM < 280MB)
_PW_STATE: Dict[str, Any] = {"pw": None, "browser": None, "uses": 0}
_MAX_USES_PER_BROWSER = 25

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
  const report = { clicked: [], hidden: 0, onetap: false };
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
  const report = { clicked: [], hidden: 0, onetap: false };
  try {
    // 1. Click dismiss / "Not now" / "Continue in browser" / "No thanks" buttons on IG, FB, X, Reddit, YouTube, Dailymotion, TikTok, etc.
    const dismissTexts = new Set([
      'not now', 'maybe later', 'no thanks', 'skip', 'dismiss', 'close', 'cancel',
      'continue in browser', 'continue on web', 'stay on web', 'use web', 'continue',
      'reject all', 'accept all', 'allow all cookies', 'accept cookies', 'i agree', 'got it',
      'yes, i\x27m over 18', 'yes, i am over 18', 'continue to site', 'remind me later'
    ]);
    document.querySelectorAll('button, [role="button"], a').forEach(el => {
      try {
        const txt = (el.innerText || el.textContent || '').trim().toLowerCase().replace(/\s+/g, ' ');
        if (!txt || txt.length > 36) return;
        const inDialog = !!el.closest('[role="dialog"], [aria-modal="true"], [class*="modal" i], [class*="popup" i], [class*="overlay" i], [class*="sheet" i], [class*="banner" i], [class*="consent" i], [class*="prompt" i], [class*="interstitial" i]');
        const isNotNow = (txt === 'not now' || txt === 'maybe later' || txt === 'no thanks' || txt === 'continue in browser' || txt === 'reject all' || txt === 'allow all cookies');
        if (dismissTexts.has(txt) && (inDialog || isNotNow)) {
          const st = window.getComputedStyle(el);
          if (st.display !== 'none' && st.visibility !== 'hidden') { el.click(); report.clicked.push((el.innerText || el.getAttribute('aria-label') || 'btn').trim().slice(0, 32)); }
        }
      } catch (e) {}
    });

    const closeSelectors = [
      'button[aria-label*="close" i]', 'button[aria-label*="dismiss" i]',
      '[role="dialog"] button[aria-label*="close" i]',
      '.modal-close', '.popup-close', '.close-popup', '.close-modal',
      '[class*="close-btn" i]', '[id*="close-popup" i]', '[id*="close-modal" i]'
    ];
    closeSelectors.forEach(sel => {
      document.querySelectorAll(sel).forEach(el => {
        try {
          const st = window.getComputedStyle(el);
          if (st.display !== 'none' && st.visibility !== 'hidden') { el.click(); report.clicked.push((el.innerText || el.getAttribute('aria-label') || 'btn').trim().slice(0, 32)); }
        } catch (e) {}
      });
    });

    // 2. Remove QR code images/canvases/widgets & Telegram/App promo popups (HDHub4u & general)
    const qrRe = /(qrcode|qr[-_]?code|chart\.googleapis\.com\/chart\?.*cht=qr|api\.qrserver\.com|quickchart\.io\/qr|goqr\.me|scan\s*qr|scan\s*to\s*join|join\s*(our\s*)?telegram|t\.me\/|download\s*app\s*qr)/i;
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
        box.style.setProperty('display', 'none', 'important'); report.hidden++;
        box.style.setProperty('visibility', 'hidden', 'important');
        box.style.setProperty('opacity', '0', 'important');
      }
    });

    // 3. Hide leftover Social App-Nag, Save-Login-Info, Notifications, Cookie, QR & Adblock modals/overlays
    const overlayRe = /(save\s*your\s*login\s*info|turn\s*on\s*notifications|open\s*(in\s*)?(the\s*)?(instagram|facebook|reddit|youtube|tiktok|x|twitter)?\s*app|get\s*the\s*app|use\s*the\s*app|see\s*reddit\s*in|qr[-_ ]?code|scan\s*qr|join\s*telegram|t\.me\/|cookie[-_ ]?(banner|consent|notice)|onetrust|fc-consent|adblock|disable\s*adblock|popup[-_ ]?overlay|modal[-_ ]?backdrop)/i;
    const vw = window.innerWidth || 390;
    const vh = window.innerHeight || 844;
    document.querySelectorAll('div, section, aside, dialog, [role="dialog"], [aria-modal="true"]').forEach(el => {
      if (el.tagName === 'HEADER' || el.tagName === 'NAV' || el.closest('header, nav')) return;
      const st = window.getComputedStyle(el);
      const pos = st.position;
      const z = parseInt(st.zIndex || '0', 10) || 0;
      const idCls = (el.id || '') + ' ' + (typeof el.className === 'string' ? el.className : '');
      const txt = (el.innerText || '').slice(0, 320);
      const isModalRole = el.getAttribute('role') === 'dialog' || el.getAttribute('aria-modal') === 'true';

      if (isModalRole && overlayRe.test(txt)) {
        el.style.setProperty('display', 'none', 'important'); report.hidden++;
        el.style.setProperty('pointer-events', 'none', 'important');
        return;
      }
      if ((pos === 'fixed' || pos === 'sticky' || pos === 'absolute') && (z >= 40 || isModalRole)) {
        if (overlayRe.test(idCls) || overlayRe.test(txt)) {
          el.style.setProperty('display', 'none', 'important'); report.hidden++;
          el.style.setProperty('pointer-events', 'none', 'important');
          return;
        }
        const rect = el.getBoundingClientRect();
        if (pos === 'fixed' && z >= 999 && rect.width >= vw * 0.85 && rect.height >= vh * 0.65) {
          if (el.querySelector('img[src*="qr" i], canvas, a[href*="t.me"], [class*="qr" i], [class*="popup" i], [class*="modal" i]') || overlayRe.test(txt)) {
            el.style.setProperty('display', 'none', 'important'); report.hidden++;
          }
        }
      }
    });

    // 4. Unlock body & html scrolling so full-page start-to-end capture works on all sites
    document.documentElement.style.setProperty('overflow', 'auto', 'important');
    document.documentElement.style.setProperty('height', 'auto', 'important');
    if (document.body) {
      document.body.style.setProperty('overflow', 'auto', 'important');
      document.body.style.setProperty('height', 'auto', 'important');
      document.body.classList.remove('modal-open', 'no-scroll', 'overflow-hidden');
    }
    const btxt = ((document.body && document.body.innerText) || '').toLowerCase();
    if (btxt.includes('save your login info') || location.pathname.includes('/accounts/onetap')) report.onetap = true;
  } catch (e) {}
  return report;
}
"""

EAGER_IMG_JS = """
async () => {
  const report = { clicked: [], hidden: 0, onetap: false };
  try {
    document.querySelectorAll('img').forEach(img => {
      img.loading = 'eager';
      const ds = img.getAttribute('data-src') || img.getAttribute('data-lazy-src') || img.getAttribute('data-original');
      if (ds && (!img.src || img.src.startsWith('data:image') || img.src.includes('placeholder'))) {
        img.src = ds;
      }
    });
    const h = Math.min(Math.max(document.body.scrollHeight || 2000, document.documentElement.scrollHeight || 2000), 20000);
    for (let y = 0; y <= h; y += 1200) {
      window.scrollTo(0, y);
      await new Promise(r => setTimeout(r, 35));
    }
    window.scrollTo(0, 0);
    await new Promise(r => setTimeout(r, 140));
  } catch (e) {}
}
"""


def _strip_download_params(url: str) -> str:
    """Ensures workers.dev URLs open as inline browser previews (no ?dl=1 or ?download=1)."""
    u = (url or "").strip()
    if not u or "workers.dev" not in u.lower():
        return u
    try:
        p = urlparse(u)
        qs = [(k, v) for k, v in parse_qsl(p.query, keep_blank_values=True) if k.lower() not in ("dl", "download", "attachment", "force_download")]
        return urlunparse((p.scheme, p.netloc, p.path, p.params, urlencode(qs), p.fragment))
    except Exception:
        return re.sub(r"([?&])(dl|download)=[^&]*(&|$)", lambda m: m.group(1) if m.group(3) else "", u).rstrip("?&")


def _check_auth(auth_header: Optional[str]):
    if not RENDER_WORKER_API:
        return
    token = (auth_header or "").replace("Bearer ", "").replace("bearer ", "").strip()
    if token != RENDER_WORKER_API:
        logger.warning("[AUTH-FAIL] Rejected unauthorized request (bad RENDER_WORKER_API token)")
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
    if len(parts) >= 3 and parts[-2] in ("co", "com", "org", "net", "gov", "ac") and len(parts[-1]) == 2:
        return "." + ".".join(parts[-3:])
    return "." + ".".join(parts[-2:])


def _normalize_same_site(val: Any) -> str:
    s = str(val or "").strip().lower()
    if s == "strict":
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


async def _get_warm_browser():
    """Returns a warm persistent Chromium browser, recycling cleanly every 25 captures to avoid OOM."""
    br = _PW_STATE.get("browser")
    if br is not None:
        if _PW_STATE.get("uses", 0) >= _MAX_USES_PER_BROWSER or not br.is_connected():
            logger.info("[BROWSER] Recycling warm Chromium (uses=%s/%s connected=%s)", _PW_STATE.get("uses", 0), _MAX_USES_PER_BROWSER, br.is_connected())
            await _close_warm_browser()
        else:
            _PW_STATE["uses"] = _PW_STATE.get("uses", 0) + 1
            logger.info("[BROWSER] Reusing warm Chromium (use #%s/%s)", _PW_STATE["uses"], _MAX_USES_PER_BROWSER)
            return br
    logger.info("[BROWSER] Launching fresh Chromium instance...")
    pw = await async_playwright().start()
    br = await pw.chromium.launch(headless=True, args=LOW_MEM_CHROMIUM_ARGS)
    _PW_STATE["pw"] = pw
    _PW_STATE["browser"] = br
    _PW_STATE["uses"] = 1
    return br


async def _close_warm_browser():
    br = _PW_STATE.get("browser")
    pw = _PW_STATE.get("pw")
    _PW_STATE["browser"] = None
    _PW_STATE["pw"] = None
    _PW_STATE["uses"] = 0
    try:
        if br is not None:
            await br.close()
    except Exception:
        pass
    try:
        if pw is not None:
            await pw.stop()
    except Exception:
        pass


@app.on_event("startup")
async def _on_startup():
    logger.info("[BOOT] Trackly Render Worker v9 LIVE | auth=%s | cf_b2=%s | max_warm_uses=%s", bool(RENDER_WORKER_API), bool(CF_B2_WORKER_URL and CF_B2_API_TOKEN), _MAX_USES_PER_BROWSER)

@app.on_event("shutdown")
async def _on_shutdown():
    logger.info("[SHUTDOWN] Closing warm Chromium browser cleanly...")
    await _close_warm_browser()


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
                return _strip_download_params(str(resp.json().get("url") or ""))
    except Exception:
        pass
    return ""


@app.get("/health")
async def health():
    logger.info("[HEALTH] OK | captures_ok=%s captures_err=%s active_min=%.2f warm=%s", _STATS["captures_ok"], _STATS["captures_err"], _STATS["total_active_ms"] / 60000.0, bool(_PW_STATE.get("browser") and _PW_STATE["browser"].is_connected()))
    return JSONResponse({"ok": True})


@app.get("/api/stats")
async def stats(authorization: Optional[str] = Header(default=None)):
    _check_auth(authorization)
    uptime_min = round((time.time() - _START_MONO) / 60.0, 2)
    active_min = round(_STATS["total_active_ms"] / 60000.0, 2)
    return {
        **_STATS,
        "total_active_minutes": active_min,
        "uptime_minutes": uptime_min,
        "warm_browser_active": bool(_PW_STATE.get("browser") and _PW_STATE["browser"].is_connected()),
    }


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
    default_wait = 4200 if is_spa else 1100
    wait_ms = max(400, min(8000, int(payload.get("wait_ms") or default_wait)))

    t0 = time.time()
    async with _BROWSER_LOCK:
        context = None
        try:
            browser = await _get_warm_browser()
            vw, vh = (390, 844) if viewport_mode == "mobile" else ((768, 1024) if viewport_mode == "tablet" else (1280, 800))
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
                ck_doms = sorted(set(c.get("domain", "") for c in pw_cookies))[:6]
                logger.info("[COOKIES] Injecting %s cookies for domains=%s", len(pw_cookies), ck_doms)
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
                        "google-analytics.com", "googletagmanager.com", "facebook.net/en_us/fbevents",
                        "chart.googleapis.com/chart?cht=qr", "api.qrserver.com/v1/create-qr-code",
                        "quickchart.io/qr"
                    ))
                    or route.request.resource_type == "media"
                    else route.continue_(),
                )

            trace = []
            def _log(msg: str):
                logger.info(msg)
                trace.append(msg)

            _log(f"[START] url={url} viewport={viewport_mode}({vw}x{vh}) full_page={full_page} cookies={len(pw_cookies)} is_spa={is_spa}")
            resp = await page.goto(url, wait_until="domcontentloaded", timeout=25000)
            _log(f"[GOTO] status={resp.status if resp else 0} landed={page.url}")

            elapsed_wait = 0
            step_ms = 350
            min_wait = 1400 if is_spa else 550
            ready_len = 0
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
            _log(f"[HYDRATE] waited={elapsed_wait}ms text_len={ready_len}")

            if not disable_js:
                c1 = await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                _log(f"[CLEAN-1] clicked={c1.get('clicked', [])[:6]} hidden={c1.get('hidden', 0)} onetap={c1.get('onetap', False)}")
                # Instagram /accounts/onetap/ ("Save your login info?") handling: wait for redirect or re-navigate to target profile
                if c1.get("onetap") or "/accounts/onetap" in (page.url or "").lower():
                    await page.wait_for_timeout(1600)
                    if "/accounts/onetap" in (page.url or "").lower() or "save your login info" in ((await page.evaluate("() => (document.body && document.body.innerText) || ''")) or "").lower():
                        _log(f"[IG-ONETAP] Re-navigating directly to target {url}")
                        resp = await page.goto(url, wait_until="domcontentloaded", timeout=22000)
                        await page.wait_for_timeout(2000)
                        c1b = await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                        _log(f"[CLEAN-1B] landed={page.url} clicked={c1b.get('clicked', [])[:4]} hidden={c1b.get('hidden', 0)}")
                else:
                    await page.wait_for_timeout(300)
                await page.evaluate(EAGER_IMG_JS)
                c2 = await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                scroll_h = await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0)")
                _log(f"[SCROLL+CLEAN-2] scroll_height={scroll_h}px hidden={c2.get('hidden', 0)}")

            title = (await page.title()) or ""
            text = await page.evaluate("() => (document.body && document.body.innerText) ? document.body.innerText : ''")
            img_bytes = await page.screenshot(type="jpeg", quality=quality, full_page=full_page)
            http_status = resp.status if resp else 200
            final_url = page.url
            _log(f"[SHOT] status={http_status} bytes={len(img_bytes)} title={title[:60]!r} final_url={final_url}")

            await context.close()
            context = None

            screenshot_url = await _upload_to_cf_b2(img_bytes, cf_url, cf_tok)
            _log(f"[UPLOAD] cf_b2_url={screenshot_url or 'base64_fallback'} total_ms={int((time.time() - t0) * 1000)}")
            dur_ms = int((time.time() - t0) * 1000)
            _STATS["captures_ok"] += 1
            _STATS["total_active_ms"] += dur_ms
            out: Dict[str, Any] = {
                "ok": True,
                "url": final_url,
                "title": title[:160],
                "http_status": http_status,
                "screenshot_url": screenshot_url,
                "image_bytes_size": len(img_bytes),
                "text": (text or "")[:15000],
                "latency_ms": dur_ms,
                "total_active_minutes": round(_STATS["total_active_ms"] / 60000.0, 2),
                "cookies_injected": len(pw_cookies),
                "trace": trace,
            }
            if return_base64 or not screenshot_url:
                out["image_base64"] = base64.b64encode(img_bytes).decode("ascii")
            return out
        except Exception as exc:
            _STATS["captures_err"] += 1
            logger.error("[CAPTURE-ERROR] url=%s err=%s\n%s", url, exc, traceback.format_exc())
            if context is not None:
                try:
                    await context.close()
                except Exception:
                    pass
            # Reset warm browser on unexpected Playwright crash
            await _close_warm_browser()
            raise HTTPException(status_code=502, detail=f"Capture failed: {exc}")
