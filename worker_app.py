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
from collections import deque
import gc
import hashlib
import hmac
import secrets
from contextlib import asynccontextmanager
import ipaddress
import logging
import socket
import sys
import traceback
import os
import re
import time
from datetime import datetime, timedelta, timezone
from typing import Any, Dict, List, Optional
from urllib.parse import urlparse, parse_qsl, urlencode, urlunparse

import httpx
from fastapi import FastAPI, Header, HTTPException, Request
from fastapi.responses import JSONResponse, HTMLResponse, PlainTextResponse
from fastapi.middleware.gzip import GZipMiddleware
from playwright.async_api import async_playwright


IST_OFFSET = timezone(timedelta(hours=5, minutes=30))

_LOG_RING = deque(maxlen=1500)
_LOG_SEQ = 0
_LAST_DISCORD_SEQ = 0
_DISCORD_MSG_ID = ""
_DISCORD_WEBHOOK_URL = (os.getenv("DISCORD_LOGS_WEBHOOK_URL") or "").strip()
_DISCORD_LOGS_ENABLED = bool(
    _DISCORD_WEBHOOK_URL
    and str(os.getenv("DISCORD_LOGS_ENABLED", "1")).strip().lower() not in ("0", "false", "no", "off")
)
_DISCORD_WEBHOOK_DEAD = False
_DISCORD_CONSECUTIVE_404 = 0
_DISCORD_SYNC_TASK = None
_DISCORD_WAKE_EVENT: Optional[asyncio.Event] = None
_DISCORD_PUSH_LOCK: Optional[asyncio.Lock] = None
_DISCORD_LAST_PUSH_AT = ""
_DISCORD_LAST_STATUS = "idle"
_DISCORD_LAST_ERROR = ""
_DISCORD_PUSH_COUNT = 0
WORKER_NAME = (os.getenv("WORKER_NAME") or os.getenv("RENDER_SERVICE_NAME") or "Render-Worker").strip()

def _pretty_worker_log_filename() -> str:
    m = re.search(r"(\d+)", WORKER_NAME)
    if m:
        return f"Render Worker {m.group(1)} logs.txt"
    clean = re.sub(r"[^A-Za-z0-9 _-]+", "", WORKER_NAME).strip() or "Render Worker"
    return f"{clean} logs.txt" 


def _get_container_ram_mb() -> float:
    """Reads live container RAM usage (MB) from cgroup v2/v1 or /proc/*/status (Python + Chromium)."""
    for cg_path in ("/sys/fs/cgroup/memory.current", "/sys/fs/cgroup/memory/memory.usage_in_bytes"):
        try:
            if os.path.exists(cg_path):
                with open(cg_path, "r") as f:
                    val = int(f.read().strip())
                if 0 < val < 64 * 1024 * 1024 * 1024:
                    return round(val / (1024 * 1024), 1)
        except Exception:
            pass
    # Fallback: sum VmRSS of all visible processes in /proc
    total_kb = 0
    try:
        for entry in os.listdir("/proc"):
            if entry.isdigit():
                try:
                    with open(f"/proc/{entry}/status", "r") as f:
                        for ln in f:
                            if ln.startswith("VmRSS:"):
                                total_kb += int(ln.split()[1])
                                break
                except Exception:
                    pass
    except Exception:
        pass
    return round(total_kb / 1024.0, 1)


def _mask_worker_secrets(text: str) -> str:
    """Variable-Form Secret Redaction: masks secrets as ${ENV_VAR_NAME} so zero secrets leak while keeping bug root-cause clear."""
    out = str(text or "")
    named_vars = (
        "CF_B2_API_TOKEN",
        "CDN_API_TOKEN",
        "MASTER_API_TOKEN",
        "WORKER_API_TOKEN",
        "RENDER_WORKER_API",
        "API_TOKEN",
        "LOG_WEBHOOK_URL",
        "DISCORD_LOGS_WEBHOOK_URL",
    )
    pairs = []
    seen = set()
    for k in named_vars:
        sv = (os.getenv(k) or "").strip()
        if sv and len(sv) > 5 and sv not in seen:
            seen.add(sv)
            pairs.append((sv, f"${{{k}}}"))
    pairs.sort(key=lambda x: len(x[0]), reverse=True)
    for sv, ph in pairs:
        if sv in out:
            out = out.replace(sv, ph)
    def _bearer_sub(m):
        s = m.group(0)
        return s if "${" in s else "Bearer ${BEARER_TOKEN}"
    out = re.sub(r"Bearer\s+[A-Za-z0-9_\-.:]{10,}", _bearer_sub, out, flags=re.I)
    out = re.sub(r"(token|secret|password|api_key)=([^&\s\"']+)", lambda m: m.group(0) if "${" in m.group(0) else f"{m.group(1)}=${{{m.group(1).upper()}_VALUE}}", out, flags=re.I)
    return out


def _emit_render_log(level: str, msg: str) -> str:
    """Writes immediately to unbuffered stdout AND in-memory ring buffer for /logs & /logs.txt."""
    ts = datetime.now(IST_OFFSET).strftime("%Y-%m-%d %H:%M:%S")
    safe_msg = _mask_worker_secrets(msg)
    global _LOG_SEQ
    lvl = str(level or "INFO").upper()
    line = f"[{ts}] [{lvl}] [{WORKER_NAME}] {safe_msg}"
    # Keep routine [HEALTH] OK on stdout only so Hooklistener 50-request history stays reserved for captures & bugs
    if not (lvl == "INFO" and safe_msg.startswith("[HEALTH] OK")):
        _LOG_SEQ += 1
        _LOG_RING.append((_LOG_SEQ, lvl, line))
    if lvl in ("ERROR", "CRITICAL") and "_DISCORD_WAKE_EVENT" in globals() and _DISCORD_WAKE_EVENT is not None:
        try:
            _DISCORD_WAKE_EVENT.set()
        except Exception:
            pass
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

_SESSION_TX_BYTES = 0
WORKER_LOGS_ENABLED = (os.getenv("WORKER_LOGS_ENABLED") or "false").strip().lower() in ("1", "true", "yes", "on")
app = FastAPI(title="Trackly Render Browser Worker v1", docs_url=None, redoc_url=None, openapi_url=None)
app.add_middleware(GZipMiddleware, minimum_size=1024)


ALLOWED_TRACKLY_ORIGINS = {
    u.strip().rstrip("/").lower()
    for u in (os.getenv("TRACKLY_URL") or "").split(",")
    if u.strip()
}

RENDER_WORKER_API = (
    os.getenv("WORKER_API_TOKEN")
    or os.getenv("RENDER_WORKER_API")
    or os.getenv("API_TOKEN")
    or ""
).strip()
DEFAULT_LOG_WEBHOOK_URL = "https://app.hooklistener.com/w/q5xcnhnsm3ez"
CDN_MAX_FILE_BYTES = 52_428_800  # 50 MiB hard cap per CDN E2E API v3.0.0

CF_B2_WORKER_URL = (os.getenv("CF_B2_WORKER_URL") or os.getenv("CDN_API_URL") or "").strip().rstrip("/")
CF_B2_API_TOKEN = (os.getenv("CF_B2_API_TOKEN") or os.getenv("CDN_API_TOKEN") or os.getenv("MASTER_API_TOKEN") or "").strip()
CF_B2_ACCOUNT = (os.getenv("CF_B2_ACCOUNT") or os.getenv("CDN_BUCKET") or "main").strip() or "main"
if CF_B2_ACCOUNT.lower() == "auto":
    CF_B2_ACCOUNT = "main"
CDN_BACKEND = (os.getenv("CDN_BACKEND") or "dual").strip().lower()
if CDN_BACKEND not in ("dual", "discord", "telegram"):
    CDN_BACKEND = "dual"
CDN_REQUIRE_HMAC = str(os.getenv("CDN_REQUIRE_HMAC") or os.getenv("REQUIRE_HMAC_SIGNING") or "0").strip().lower() in ("1", "true", "yes", "on")

def _get_active_worker_token() -> str:
    return (
        os.getenv("WORKER_API_TOKEN")
        or os.getenv("RENDER_WORKER_API")
        or os.getenv("API_TOKEN")
        or RENDER_WORKER_API
        or ""
    ).strip()

def _get_allowed_origins() -> set:
    env_val = (os.getenv("TRACKLY_URL") or "").strip()
    if env_val:
        return {u.strip().rstrip("/").lower() for u in env_val.split(",") if u.strip()}
    return ALLOWED_TRACKLY_ORIGINS

def _verify_trackly_caller(request: Request):
    """<1ms O(1) mutual verification: fail-closed shared WORKER_API_TOKEN/RENDER_WORKER_API + strict TRACKLY_URL origin allowlist."""
    expected = _get_active_worker_token()
    if not expected:
        logger.error("[AUTH-FAIL] WORKER_API_TOKEN / RENDER_WORKER_API not configured; rejecting (fail-closed)")
        raise HTTPException(status_code=503, detail="Worker API token not configured")
    raw = (request.headers.get("authorization") or request.headers.get("x-worker-token") or "").strip()
    token = raw[7:].strip() if raw.lower().startswith("bearer ") else raw
    if not token or not hmac.compare_digest(token, expected):
        logger.warning("[AUTH-FAIL] Rejected unauthorized request (bad worker token)")
        raise HTTPException(status_code=401, detail="Unauthorized worker token")
    allowed = _get_allowed_origins()
    if not allowed:
        logger.error("[AUTH-FAIL] TRACKLY_URL allowlist not configured; rejecting (fail-closed mutual auth)")
        raise HTTPException(status_code=503, detail="TRACKLY_URL not configured on worker")
    _raw_co = (request.headers.get("x-trackly-origin") or request.headers.get("origin") or "").strip().rstrip("/").lower()
    _pco = urlparse(_raw_co)
    caller_orig = f"{_pco.scheme}://{_pco.netloc}" if (_pco.scheme and _pco.netloc) else _raw_co
    if not caller_orig or caller_orig not in allowed:
        logger.warning("[AUTH-FAIL] Rejected origin=%r not in TRACKLY_URL allowlist", caller_orig)
        raise HTTPException(status_code=403, detail="Origin not in TRACKLY_URL allowlist")

_BROWSER_LOCK = asyncio.Semaphore(1)
_START_MONO = time.time()
_STATS: Dict[str, Any] = {
    "captures_ok": 0,
    "captures_err": 0,
    "total_active_ms": 0,
    "started_at": datetime.now(timezone.utc).isoformat(),
}

# Warm persistent Playwright/Browser handle (recycled every 25 captures to keep RAM < 280MB)
_PW_STATE: Dict[str, Any] = {"pw": None, "browser": None, "uses": 0, "last_used_ts": 0.0}
_HTTP_CLIENT: Optional[httpx.AsyncClient] = None

def _get_http_client() -> httpx.AsyncClient:
    global _HTTP_CLIENT
    if _HTTP_CLIENT is None or _HTTP_CLIENT.is_closed:
        _HTTP_CLIENT = httpx.AsyncClient(timeout=22.0, limits=httpx.Limits(max_connections=10, max_keepalive_connections=5))
    return _HTTP_CLIENT

_MAX_USES_PER_BROWSER = int(os.getenv("MAX_USES_PER_BROWSER") or "2")
_RAM_RECYCLE_MB = float(os.getenv("RAM_RECYCLE_MB") or "220")
_IDLE_CLOSE_SECONDS = float(os.getenv("BROWSER_IDLE_CLOSE_SECONDS") or "35")


def _get_total_tree_rss_mb() -> float:
    """Sums RSS memory (MB) across Python + Playwright Node + all Chromium child processes on Linux (Render 512MB Guard)."""
    total_kb = 0
    try:
        for entry in os.listdir("/proc"):
            if not entry.isdigit():
                continue
            try:
                with open(f"/proc/{entry}/status", "r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        if line.startswith("VmRSS:"):
                            parts = line.split()
                            if len(parts) >= 2 and parts[1].isdigit():
                                total_kb += int(parts[1])
                            break
            except Exception:
                continue
    except Exception:
        pass
    return round(total_kb / 1024.0, 1)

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
    "--js-flags=--max-old-space-size=96",
    "--disable-gpu-shader-disk-cache",
    "--disable-site-isolation-trials",
    "--disable-features=IsolateOrigins,site-per-process,Translate,BackForwardCache,MediaRouter",
    "--disk-cache-size=1",
    "--media-cache-size=1",
    "--aggressive-cache-discard",
    "--disable-accelerated-2d-canvas",
    "--disable-canvas-aa",
]

STEALTH_INIT_JS = r"""
(() => {
  try {
    Object.defineProperty(navigator, 'webdriver', { get: () => undefined });
    Object.defineProperty(navigator, 'languages', { get: () => ['en-US', 'en'] });
    Object.defineProperty(navigator, 'hardwareConcurrency', { get: () => 8 });
    Object.defineProperty(navigator, 'deviceMemory', { get: () => 8 });
    if (!window.chrome) window.chrome = { runtime: {}, loadTimes: () => ({}), csi: () => ({}) };
    if (window.navigator && window.navigator.permissions && window.navigator.permissions.query) {
      const origQuery = window.navigator.permissions.query.bind(window.navigator.permissions);
      window.navigator.permissions.query = (p) => (
        p && p.name === 'notifications'
          ? Promise.resolve({ state: Notification.permission })
          : origQuery(p)
      );
    }
    try {
      const getParam = WebGLRenderingContext.prototype.getParameter;
      WebGLRenderingContext.prototype.getParameter = function(param) {
        if (param === 37445) return 'Google Inc. (Qualcomm)';
        if (param === 37446) return 'ANGLE (Qualcomm, Adreno (TM) 740, OpenGL ES 3.2)';
        return getParam.apply(this, arguments);
      };
    } catch (e) {}
  } catch (e) {}
})();
"""

CLEAN_OVERLAYS_AND_QR_JS = r"""
() => {
  const report = { clicked: [], hidden: 0, onetap: false };
  try {
    // 1. Click dismiss / "Not now" / "Continue in browser" / "No thanks" buttons on IG, FB, X, Reddit, YouTube, Dailymotion, TikTok, etc.
    const dismissTexts = new Set([
      'not now', 'maybe later', 'no thanks', 'skip', 'dismiss', 'close', 'cancel',
      'continue in browser', 'continue on web', 'stay on web', 'use web', 'continue',
      'reject all', 'accept all', 'allow all cookies', 'accept cookies', 'decline optional cookies',
      'only allow essential cookies', 'essential cookies only', 'i agree', 'got it',
      'block', 'deny', 'never', "don't allow", 'do not allow', 'no, thanks',
      "yes, i'm over 18", 'yes, i am over 18', 'continue to site', 'remind me later'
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
    const overlayRe = /(save\s*your\s*login\s*info|turn\s*on\s*notifications|allow\s*location|save\s*location|know\s*your\s*location|use\s*your\s*location|share\s*your\s*location|location\s*permission|open\s*(in\s*)?(the\s*)?(instagram|facebook|reddit|youtube|tiktok|x|twitter)?\s*app|get\s*the\s*app|use\s*the\s*app|see\s*reddit\s*in|qr[-_ ]?code|scan\s*qr|join\s*telegram|t\.me\/|cookie[-_ ]?(banner|consent|notice)|onetrust|fc-consent|adblock|disable\s*adblock|popup[-_ ]?overlay|modal[-_ ]?backdrop)/i;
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

EAGER_IMG_JS = r"""
async (maxScroll) => {
  try {
    const cap = Number(maxScroll) || 100000;
    const rootEl = document.getElementById('react-root');
    if (rootEl) {
      rootEl.style.setProperty('overflow', 'visible', 'important');
      rootEl.style.setProperty('height', 'auto', 'important');
    }
    document.querySelectorAll('img').forEach(img => {
      img.loading = 'eager';
      const ds = img.getAttribute('data-src') || img.getAttribute('data-lazy-src') || img.getAttribute('data-original');
      if (ds && (!img.src || img.src.startsWith('data:image') || img.src.includes('placeholder'))) {
        img.src = ds;
      }
    });
    const h = Math.min(Math.max(document.body.scrollHeight || 1600, document.documentElement.scrollHeight || 1600), cap);
    const step = h > 15000 ? 2800 : 1600;
    for (let y = 0; y <= h; y += step) {
      window.scrollTo(0, y);
      await new Promise(r => setTimeout(r, 25));
    }
    window.scrollTo(0, 0);
    await new Promise(r => setTimeout(r, 100));
  } catch (e) {}
}
"""


def _strip_download_params(url: str) -> str:
    """Ensures unsigned legacy workers.dev URLs open as inline previews; NEVER tampers with v7 signed URLs."""
    u = (url or "").strip()
    if not u or "workers.dev" not in u.lower():
        return u
    low = u.lower()
    if "signature=" in low or "&sig=" in low or "?sig=" in low or "ed25519_sig=" in low:
        return u
    try:
        p = urlparse(u)
        qs = [(k, v) for k, v in parse_qsl(p.query, keep_blank_values=True) if k.lower() not in ("dl", "download", "attachment", "force_download")]
        return urlunparse((p.scheme, p.netloc, p.path, p.params, urlencode(qs), p.fragment))
    except Exception:
        return re.sub(r"([?&])(dl|download)=[^&]*(&|$)", lambda m: m.group(1) if m.group(3) else "", u).rstrip("?&")


def _check_auth(auth_header: Optional[str]):
    if not RENDER_WORKER_API:
        logger.error("[AUTH-FAIL] RENDER_WORKER_API env var not configured; rejecting request (fail-closed)")
        raise HTTPException(status_code=503, detail="Worker RENDER_WORKER_API not configured")
    raw = (auth_header or "").strip()
    token = raw[7:].strip() if raw.lower().startswith("bearer ") else raw
    if not token or not hmac.compare_digest(token, RENDER_WORKER_API):
        logger.warning("[AUTH-FAIL] Rejected unauthorized request (bad RENDER_WORKER_API token)")
        raise HTTPException(status_code=401, detail="Invalid RENDER_WORKER_API token")


def _is_private_ip(ip_str: str) -> bool:
    try:
        ip = ipaddress.ip_address(ip_str.strip())
        if isinstance(ip, ipaddress.IPv6Address):
            if ip.ipv4_mapped is not None:
                ip = ip.ipv4_mapped
            elif ip.sixtofour is not None and _is_private_ip(str(ip.sixtofour)):
                return True
            elif ip.teredo is not None:
                if _is_private_ip(str(ip.teredo[0])) or _is_private_ip(str(ip.teredo[1])):
                    return True
        if ip.version == 4 and ip in ipaddress.ip_network("100.64.0.0/10"):
            return True
        return (
            not ip.is_global
            or ip.is_private
            or ip.is_loopback
            or ip.is_link_local
            or ip.is_multicast
            or ip.is_reserved
            or ip.is_unspecified
        )
    except ValueError:
        return True


def _is_obfuscated_or_local_host(host: str) -> bool:
    h = (host or "").strip().lower().rstrip(".")
    if not h:
        return True
    if h in ("localhost", "localhost.localdomain", "metadata.google.internal", "metadata", "ip6-localhost", "ip6-loopback"):
        return True
    if h.endswith((".local", ".internal", ".localhost", ".home.arpa", ".localdomain")):
        return True
    if re.fullmatch(r"\d+", h) or re.fullmatch(r"0x[0-9a-f]+", h):
        return True
    parts = h.split(".")
    if len(parts) in (2, 3, 4) and all(re.fullmatch(r"(?:0x[0-9a-f]+|0[0-7]+|\d+)", p) for p in parts):
        if any((p.startswith("0x") or (len(p) > 1 and p.startswith("0"))) for p in parts) or len(parts) < 4:
            return True
    return False


async def _validate_url(url: str) -> str:
    u = (url or "").strip()
    if not u.startswith(("http://", "https://")) or len(u) > 2048:
        raise HTTPException(status_code=400, detail="Only valid http/https URLs allowed")
    p = urlparse(u)
    host = (p.hostname or "").strip().lower()
    if _is_obfuscated_or_local_host(host):
        raise HTTPException(status_code=400, detail="Private/local/obfuscated URLs blocked")
    try:
        ipaddress.ip_address(host)
        if _is_private_ip(host):
            raise HTTPException(status_code=400, detail="Private/reserved IP blocked")
    except ValueError:
        try:
            loop = asyncio.get_running_loop()
            infos = await asyncio.wait_for(loop.getaddrinfo(host, None), timeout=4.0)
        except Exception:
            raise HTTPException(status_code=400, detail="Hostname could not be resolved (SSRF fail-closed)")
        if not infos:
            raise HTTPException(status_code=400, detail="Hostname returned no DNS records")
        for info in infos:
            if _is_private_ip(info[4][0]):
                raise HTTPException(status_code=400, detail="Hostname resolves to private IP")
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

    if host.endswith("instagram.com"):
        _add_one("ig_nrcb", "1", ".instagram.com", "/", True, False, "Lax")
    return out[:150]


async def _get_warm_browser():
    """Returns a low-RAM Chromium browser, recycling every 2 captures OR whenever container RSS >= 220MB to prevent Render 512MB OOM."""
    rss_mb = _get_total_tree_rss_mb()
    br = _PW_STATE.get("browser")
    if br is not None:
        if _PW_STATE.get("uses", 0) >= _MAX_USES_PER_BROWSER or rss_mb >= _RAM_RECYCLE_MB or not br.is_connected():
            logger.info("[BROWSER-OOM-GUARD] Recycling Chromium (uses=%s/%s rss=%.1fMB/%.0fMB connected=%s)", _PW_STATE.get("uses", 0), _MAX_USES_PER_BROWSER, rss_mb, _RAM_RECYCLE_MB, br.is_connected())
            await _close_warm_browser()
        else:
            _PW_STATE["uses"] = _PW_STATE.get("uses", 0) + 1
            _PW_STATE["last_used_ts"] = time.time()
            logger.info("[BROWSER] Reusing warm Chromium (use #%s/%s rss=%.1fMB)", _PW_STATE["uses"], _MAX_USES_PER_BROWSER, rss_mb)
            return br
    logger.info("[BROWSER] Launching fresh low-RAM Chromium (rss=%.1fMB)...", rss_mb)
    pw = await async_playwright().start()
    br = await pw.chromium.launch(headless=True, args=LOW_MEM_CHROMIUM_ARGS)
    _PW_STATE["pw"] = pw
    _PW_STATE["browser"] = br
    _PW_STATE["uses"] = 1
    _PW_STATE["last_used_ts"] = time.time()
    return br


async def _close_warm_browser():
    br = _PW_STATE.get("browser")
    pw = _PW_STATE.get("pw")
    _PW_STATE["browser"] = None
    _PW_STATE["pw"] = None
    _PW_STATE["uses"] = 0
    _PW_STATE["last_used_ts"] = 0.0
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
    gc.collect()


async def _idle_browser_reaper_loop():
    """Closes idle Chromium after 35s of inactivity OR high RSS so Render 512MB Free Tier never OOMs."""
    while True:
        await asyncio.sleep(15.0)
        try:
            if _PW_STATE.get("browser") is None:
                continue
            if _BROWSER_LOCK.locked():
                continue
            idle_s = time.time() - float(_PW_STATE.get("last_used_ts") or 0.0)
            rss_mb = _get_total_tree_rss_mb()
            if idle_s >= _IDLE_CLOSE_SECONDS or rss_mb >= _RAM_RECYCLE_MB:
                async with _BROWSER_LOCK:
                    if _PW_STATE.get("browser") is not None:
                        logger.info("[BROWSER-REAPER] Auto-closing idle/heavy Chromium (idle=%.0fs rss=%.1fMB)", idle_s, rss_mb)
                        await _close_warm_browser()
        except Exception:
            pass


def _get_discord_wake_event() -> asyncio.Event:
    global _DISCORD_WAKE_EVENT
    if _DISCORD_WAKE_EVENT is None:
        _DISCORD_WAKE_EVENT = asyncio.Event()
    return _DISCORD_WAKE_EVENT


def _get_discord_push_lock() -> asyncio.Lock:
    global _DISCORD_PUSH_LOCK
    if _DISCORD_PUSH_LOCK is None:
        _DISCORD_PUSH_LOCK = asyncio.Lock()
    return _DISCORD_PUSH_LOCK


def _is_hooklistener_webhook(url: str) -> bool:
    u = (url or "").strip()
    if not u:
        return False
    try:
        p = urlparse(u)
        if p.scheme != "https":
            return False
        if (p.hostname or "").lower() not in ("app.hooklistener.com", "hooklistener.com"):
            return False
        parts = [seg for seg in p.path.split("/") if seg]
        return len(parts) >= 2 and parts[0] in ("w", "webhook", "webhooks")
    except Exception:
        return False


def _is_valid_discord_webhook(url: str) -> bool:
    u = (url or "").strip()
    if not u:
        return False
    if _is_hooklistener_webhook(u):
        return True
    try:
        p = urlparse(u)
        if p.scheme != "https":
            return False
        host = (p.hostname or "").lower()
        if host not in ("discord.com", "discordapp.com", "canary.discord.com", "ptb.discord.com"):
            return False
        return p.path.startswith("/api/webhooks/")
    except Exception:
        return False


def _apply_discord_webhook_config(webhook_url: str, enabled: bool, wake: bool = True):
    global _DISCORD_WEBHOOK_URL, _DISCORD_LOGS_ENABLED, _DISCORD_WEBHOOK_DEAD, _DISCORD_MSG_ID, _DISCORD_CONSECUTIVE_404, _DISCORD_LAST_ERROR
    new_u = str(webhook_url or "").strip()
    if new_u and not _is_valid_discord_webhook(new_u):
        logger.warning("[ADMIN-CMD] Rejected non-Discord webhook URL")
        new_u = ""
        enabled = False
    changed = (new_u != _DISCORD_WEBHOOK_URL) or (bool(enabled and new_u) != _DISCORD_LOGS_ENABLED)
    if new_u != _DISCORD_WEBHOOK_URL:
        _DISCORD_MSG_ID = ""
        _DISCORD_WEBHOOK_DEAD = False
        _DISCORD_CONSECUTIVE_404 = 0
        _DISCORD_LAST_ERROR = ""
    _DISCORD_WEBHOOK_URL = new_u
    _DISCORD_LOGS_ENABLED = bool(enabled and new_u)
    if _DISCORD_LOGS_ENABLED:
        _DISCORD_WEBHOOK_DEAD = False
        _DISCORD_CONSECUTIVE_404 = 0
    if wake and changed and _DISCORD_WAKE_EVENT is not None:
        try:
            _DISCORD_WAKE_EVENT.set()
        except Exception:
            pass
    return changed


def _get_discord_status_dict() -> Dict[str, Any]:
    return {
        "worker": WORKER_NAME,
        "enabled": bool(_DISCORD_LOGS_ENABLED and _DISCORD_WEBHOOK_URL),
        "configured": bool(_DISCORD_WEBHOOK_URL),
        "dead": bool(_DISCORD_WEBHOOK_DEAD),
        "message_id": _DISCORD_MSG_ID,
        "buffered_lines": len(_LOG_RING),
        "log_seq": _LOG_SEQ,
        "last_pushed_seq": _LAST_DISCORD_SEQ,
        "push_count": _DISCORD_PUSH_COUNT,
        "last_push_at": _DISCORD_LAST_PUSH_AT,
        "last_status": _DISCORD_LAST_STATUS,
        "last_error": _DISCORD_LAST_ERROR,
        "interval_seconds": 120,
        "ram_mb": _get_container_ram_mb(),
        "loop_running": bool(_DISCORD_SYNC_TASK is not None and not _DISCORD_SYNC_TASK.done()),
    }


async def _push_worker_logs_once(cli: httpx.AsyncClient, force: bool = False) -> float:
    global _LAST_DISCORD_SEQ, _DISCORD_MSG_ID, _DISCORD_WEBHOOK_DEAD, _DISCORD_CONSECUTIVE_404
    global _DISCORD_LAST_PUSH_AT, _DISCORD_LAST_STATUS, _DISCORD_LAST_ERROR, _DISCORD_PUSH_COUNT
    import json as _json

    async with _get_discord_push_lock():
        wh = (_DISCORD_WEBHOOK_URL or DEFAULT_LOG_WEBHOOK_URL).strip()
        if not _DISCORD_LOGS_ENABLED or not wh or not _is_valid_discord_webhook(wh):
            _DISCORD_LAST_STATUS = "disabled"
            return 180.0
        if _DISCORD_WEBHOOK_DEAD and not force:
            _DISCORD_LAST_STATUS = "webhook_404_paused"
            return 300.0

        now_ist = datetime.now(IST_OFFSET).strftime("%d %b %Y, %I:%M:%S %p IST")
        cur_seq = _LOG_SEQ

        # MODE A: Hooklistener (app.hooklistener.com) — Delta JSON <= 96 KB (under 128 KB stored cap), zero empty heartbeats
        if _is_hooklistener_webhook(wh):
            delta = [e for e in _LOG_RING if isinstance(e, tuple) and e[0] > _LAST_DISCORD_SEQ]
            if not delta and not force:
                _DISCORD_LAST_STATUS = "idle_no_new_logs"
                return 180.0
            if not delta and force:
                delta = [e for e in list(_LOG_RING)[-40:] if isinstance(e, tuple)] or [(cur_seq, "INFO", f"[{now_ist}] [INFO] [{WORKER_NAME}] Force-push test OK")]

            def _pack_hl(entries, max_b=96_000):
                errs = sum(1 for _, lv, _ in entries if lv in ("ERROR", "CRITICAL"))
                warns = sum(1 for _, lv, _ in entries if lv in ("WARN", "WARNING"))
                sel, used, trunc = [], 0, False
                budget = max(4096, max_b - 1024)
                for _, _, ln in reversed(entries):
                    s = ln if len(ln) <= 2000 else (ln[:1980] + "...[truncated]")
                    c = len(s.encode("utf-8", errors="replace")) + 4
                    if used + c > budget:
                        trunc = True
                        break
                    sel.append(s)
                    used += c
                sel.reverse()
                payload_obj = {
                    "service": WORKER_NAME,
                    "event": "worker_logs_batch",
                    "sent_at_ist": now_ist,
                    "ram_mb": _get_container_ram_mb(),
                    "captures_ok": _STATS.get("captures_ok", 0),
                    "captures_err": _STATS.get("captures_err", 0),
                    "error_count": errs,
                    "warning_count": warns,
                    "total_lines_sent": len(sel),
                    "truncated": trunc,
                    "lines": sel,
                }
                return _json.dumps(payload_obj, ensure_ascii=False).encode("utf-8", errors="replace")

            body_bytes = _pack_hl(delta, 96_000)
            hdrs = {"Content-Type": "application/json; charset=utf-8", "User-Agent": "Trackly-Worker-Logger/14", "X-Trackly-Service": WORKER_NAME}
            try:
                r = await cli.post(wh, content=body_bytes, headers=hdrs)
                if r.status_code == 413:
                    body_bytes = _pack_hl(delta[-60:], 32_000)
                    r = await cli.post(wh, content=body_bytes, headers=hdrs)
                if 200 <= r.status_code < 300:
                    _LAST_DISCORD_SEQ = cur_seq
                    _DISCORD_LAST_PUSH_AT = now_ist
                    _DISCORD_LAST_STATUS = "ok_hooklistener"
                    _DISCORD_LAST_ERROR = ""
                    _DISCORD_PUSH_COUNT += 1
                    _DISCORD_CONSECUTIVE_404 = 0
                    _DISCORD_WEBHOOK_DEAD = False
                    return 180.0
                elif r.status_code == 429:
                    ra_val = r.headers.get("Retry-After")
                    retry_s = max(30.0, min(600.0, float(ra_val or 90.0) + 5.0))
                    _DISCORD_LAST_STATUS = "rate_limited"
                    _DISCORD_LAST_ERROR = f"HTTP 429 Retry-After={retry_s:.0f}s"
                    return retry_s
                elif r.status_code == 404:
                    _DISCORD_CONSECUTIVE_404 += 1
                    _DISCORD_LAST_STATUS = "webhook_not_found"
                    _DISCORD_LAST_ERROR = "Hooklistener webhook returned HTTP 404"
                    if _DISCORD_CONSECUTIVE_404 >= 3:
                        _DISCORD_WEBHOOK_DEAD = True
                    return 180.0
                _DISCORD_LAST_STATUS = f"hooklistener_http_{r.status_code}"
                _DISCORD_LAST_ERROR = f"POST HTTP {r.status_code}: {(r.text or '')[:140]}"
            except Exception as exc:
                _DISCORD_LAST_STATUS = "network_error"
                _DISCORD_LAST_ERROR = str(exc)[:180]
            return 180.0

        # MODE B: Legacy Discord Webhook
        fname = _pretty_worker_log_filename()
        if not force and _LOG_SEQ == _LAST_DISCORD_SEQ and _DISCORD_MSG_ID:
            _emit_render_log("INFO", f"[HEARTBEAT] Worker alive · RAM {_get_container_ram_mb()}MB/512MB · captures_ok={_STATS.get('captures_ok', 0)}")

        lines = [e[2] if isinstance(e, tuple) else str(e) for e in _LOG_RING]
        txt = ("\n".join(lines) + "\n") if lines else f"[{now_ist}] [INFO] [{WORKER_NAME}] Worker online...\n"
        raw = txt.encode("utf-8", errors="replace")[-550_000:]
        cap = f"🖥️ **{fname[:-9]} Live Logs** · Updated `{now_ist}` · RAM `{_get_container_ram_mb()}MB/512MB` · `{len(lines)}` lines · Sync `Every 2m`"
        files = {"files[0]": (fname, raw, "text/plain; charset=utf-8")}
        cur_seq = _LOG_SEQ

        try:
            if _DISCORD_MSG_ID:
                r = await cli.patch(
                    f"{wh}/messages/{_DISCORD_MSG_ID}",
                    data={"payload_json": _json.dumps({"content": cap, "attachments": []})},
                    files=files,
                )
                if r.status_code in (200, 204):
                    _LAST_DISCORD_SEQ = cur_seq
                    _DISCORD_LAST_PUSH_AT = now_ist
                    _DISCORD_LAST_STATUS = "ok_patched"
                    _DISCORD_LAST_ERROR = ""
                    _DISCORD_PUSH_COUNT += 1
                    _DISCORD_CONSECUTIVE_404 = 0
                    _DISCORD_WEBHOOK_DEAD = False
                    return 120.0
                elif r.status_code == 429:
                    ra_val = r.headers.get("Retry-After")
                    if not ra_val:
                        try:
                            ra_val = (r.json() or {}).get("retry_after")
                        except Exception:
                            ra_val = None
                    retry_s = max(20.0, min(600.0, float(ra_val or 60.0) + 4.0))
                    _DISCORD_LAST_STATUS = "rate_limited"
                    _DISCORD_LAST_ERROR = f"HTTP 429 Retry-After={retry_s:.0f}s"
                    return retry_s
                elif r.status_code == 404:
                    pr = await cli.get(wh)
                    if pr.status_code == 404:
                        _DISCORD_CONSECUTIVE_404 += 1
                        _DISCORD_LAST_STATUS = "webhook_not_found"
                        _DISCORD_LAST_ERROR = "Webhook returned HTTP 404 (invalid or deleted)"
                        if _DISCORD_CONSECUTIVE_404 >= 3:
                            _DISCORD_WEBHOOK_DEAD = True
                        return 120.0
                    _DISCORD_MSG_ID = ""
                else:
                    _DISCORD_LAST_STATUS = f"patch_http_{r.status_code}"
                    _DISCORD_LAST_ERROR = f"PATCH HTTP {r.status_code}: {(r.text or '')[:140]}"
                    if r.status_code in (400, 405):
                        _DISCORD_MSG_ID = ""
                    else:
                        return 120.0

            if not _DISCORD_MSG_ID:
                r = await cli.post(
                    f"{wh}?wait=true",
                    data={"payload_json": _json.dumps({"content": cap, "username": fname[:-9]})},
                    files=files,
                )
                if r.status_code == 404:
                    _DISCORD_CONSECUTIVE_404 += 1
                    _DISCORD_LAST_STATUS = "webhook_not_found"
                    _DISCORD_LAST_ERROR = "Webhook POST returned HTTP 404 (invalid or deleted)"
                    if _DISCORD_CONSECUTIVE_404 >= 3:
                        _DISCORD_WEBHOOK_DEAD = True
                    return 120.0
                elif r.status_code == 429:
                    ra_val = r.headers.get("Retry-After")
                    if not ra_val:
                        try:
                            ra_val = (r.json() or {}).get("retry_after")
                        except Exception:
                            ra_val = None
                    retry_s = max(20.0, min(600.0, float(ra_val or 60.0) + 4.0))
                    _DISCORD_LAST_STATUS = "rate_limited"
                    _DISCORD_LAST_ERROR = f"HTTP 429 Retry-After={retry_s:.0f}s"
                    return retry_s
                elif r.status_code in (200, 201):
                    mid = str((r.json() or {}).get("id") or "").strip()
                    if mid:
                        _DISCORD_MSG_ID = mid
                    _LAST_DISCORD_SEQ = cur_seq
                    _DISCORD_LAST_PUSH_AT = now_ist
                    _DISCORD_LAST_STATUS = "ok_created"
                    _DISCORD_LAST_ERROR = ""
                    _DISCORD_PUSH_COUNT += 1
                    _DISCORD_CONSECUTIVE_404 = 0
                    _DISCORD_WEBHOOK_DEAD = False
                    return 120.0
                else:
                    _DISCORD_LAST_STATUS = f"post_http_{r.status_code}"
                    _DISCORD_LAST_ERROR = f"POST HTTP {r.status_code}: {(r.text or '')[:140]}"
        except Exception as exc:
            _DISCORD_LAST_STATUS = "network_error"
            _DISCORD_LAST_ERROR = str(exc)[:180]
            try:
                sys.stderr.write(f"[discord_worker_logs] push error: {exc}\n")
            except Exception:
                pass
        return 120.0


def _worker_stagger_offset_seconds() -> float:
    m = re.search(r"(\d+)", WORKER_NAME)
    idx = int(m.group(1)) if m else (abs(hash(WORKER_NAME)) % 11 + 1)
    return float(((idx - 1) % 12 + 1) * 9)


async def _discord_worker_logs_loop():
    wake_ev = _get_discord_wake_event()
    init_wait = _worker_stagger_offset_seconds()
    try:
        await asyncio.wait_for(wake_ev.wait(), timeout=init_wait)
        wake_ev.clear()
    except asyncio.TimeoutError:
        pass
    async with httpx.AsyncClient(timeout=20.0) as cli:
        while True:
            sleep_s = await _push_worker_logs_once(cli, force=False)
            wait_s = max(30.0, min(610.0, float(sleep_s or 120.0)))
            try:
                await asyncio.wait_for(wake_ev.wait(), timeout=wait_s)
                wake_ev.clear()
                await _push_worker_logs_once(cli, force=True)
            except asyncio.TimeoutError:
                pass


@asynccontextmanager
async def _worker_lifespan(_app: FastAPI):
    global _DISCORD_SYNC_TASK, _HTTP_CLIENT
    logger.info("[BOOT] Trackly Render Worker v11 CDN-v3 LIVE | auth=%s | cdn_v3=%s | log_webhook=hooklistener | max_warm_uses=%s | ram_guard=%.0fMB | idle_close=%.0fs", bool(RENDER_WORKER_API), bool(CF_B2_WORKER_URL and CF_B2_API_TOKEN), _MAX_USES_PER_BROWSER, _RAM_RECYCLE_MB, _IDLE_CLOSE_SECONDS)
    _DISCORD_SYNC_TASK = asyncio.create_task(_discord_worker_logs_loop())
    reaper_task = asyncio.create_task(_idle_browser_reaper_loop())
    try:
        yield
    finally:
        reaper_task.cancel()
        if _DISCORD_SYNC_TASK:
            _DISCORD_SYNC_TASK.cancel()
        logger.info("[SHUTDOWN] Closing warm Chromium browser & HTTP client cleanly...")
        await _close_warm_browser()
        try:
            if _HTTP_CLIENT is not None and not _HTTP_CLIENT.is_closed:
                await _HTTP_CLIENT.aclose()
                _HTTP_CLIENT = None
        except Exception:
            pass

app.router.lifespan_context = _worker_lifespan


def _build_cdn_v3_headers(method: str, path: str, token: str, require_hmac: bool = False) -> Dict[str, str]:
    headers: Dict[str, str] = {"Authorization": f"Bearer {token}"}
    if require_hmac and token:
        ts = str(int(time.time()))
        nonce = secrets.token_hex(16)
        canonical = f"{method.upper()}\n{path}\n{ts}\n{nonce}"
        sig = hmac.new(token.encode("utf-8"), canonical.encode("utf-8"), hashlib.sha256).hexdigest()
        headers["X-Timestamp"] = ts
        headers["X-Nonce"] = nonce
        headers["X-Signature"] = sig
    return headers


async def _upload_to_cf_b2(
    img_bytes: bytes,
    cf_url: str,
    cf_tok: str,
    cf_account: str = "",
    cdn_backend: str = "",
    require_hmac: Optional[bool] = None,
) -> str:
    """Uploads snapshot strictly via CDN E2E API v3.0.0 (POST /api/v1/upload multipart + signed_url / POST /api/v1/links)."""
    if not (cf_url and cf_tok and img_bytes):
        return ""
    if len(img_bytes) > CDN_MAX_FILE_BYTES:
        logger.warning("[CDN-V3-ERR] Snapshot %d bytes exceeds 50 MiB CDN v3.0.0 hard cap", len(img_bytes))
        return ""
    base = cf_url.rstrip("/")
    bucket = (cf_account or CF_B2_ACCOUNT or "main").strip()
    if not bucket or bucket.lower() == "auto":
        bucket = "main"
    backend = (cdn_backend or CDN_BACKEND or "dual").strip().lower()
    if backend not in ("dual", "discord", "telegram"):
        backend = "dual"
    use_hmac = CDN_REQUIRE_HMAC if require_hmac is None else bool(require_hmac)

    sha256_hex = hashlib.sha256(img_bytes).hexdigest()
    stamp = datetime.now(IST_OFFSET).strftime("%Y%m%d-%H%M%S")
    fname = f"RW-{stamp}-{sha256_hex[:10]}.jpg"
    path = "/api/v1/upload"
    form_data = {
        "bucket": bucket,
        "folder": "snapshots",
        "tags": "trackly,worker,snapshot",
        "backend": backend,
    }
    client = _get_http_client()
    for attempt in range(3):
        try:
            headers = _build_cdn_v3_headers("POST", path, cf_tok, require_hmac=use_hmac)
            files = {"file": (fname, img_bytes, "image/jpeg")}
            resp = await client.post(f"{base}{path}", headers=headers, data=form_data, files=files)
            if resp.status_code in (503, 429) and attempt < 2:
                ra = resp.headers.get("Retry-After")
                try:
                    wait_s = max(1.0, min(5.0, float(ra or 1.2)))
                except Exception:
                    wait_s = 1.5
                await asyncio.sleep(wait_s)
                continue
            ct = (resp.headers.get("content-type") or "").lower()
            if resp.status_code not in (200, 201) or "json" not in ct:
                logger.warning("[CDN-V3-ERR] attempt=%d status=%s ct=%s", attempt + 1, resp.status_code, ct)
                if resp.status_code in (500, 502, 504) and attempt < 2:
                    await asyncio.sleep(1.2)
                    continue
                return ""
            j = resp.json()
            file_obj = j.get("file") if isinstance(j.get("file"), dict) else {}
            signed_url = str(j.get("signed_url") or file_obj.get("signed_url") or "").strip()
            if signed_url.startswith("/"):
                signed_url = f"{base}{signed_url}"
            if signed_url:
                return signed_url

            file_id = str(j.get("id") or file_obj.get("id") or j.get("token") or file_obj.get("token") or "").strip()
            if file_id:
                try:
                    l_path = "/api/v1/links"
                    l_hdrs = _build_cdn_v3_headers("POST", l_path, cf_tok, require_hmac=use_hmac)
                    l_hdrs["Content-Type"] = "application/json"
                    lr = await client.post(
                        f"{base}{l_path}",
                        headers=l_hdrs,
                        json={"file_id": file_id, "expires_in_sec": 31536000, "inline": True, "label": fname[:64]},
                    )
                    if lr.status_code in (200, 201) and "json" in (lr.headers.get("content-type") or "").lower():
                        lj = lr.json()
                        link_obj = lj.get("link") if isinstance(lj.get("link"), dict) else {}
                        minted = str(lj.get("url") or lj.get("signed_url") or link_obj.get("url") or "").strip()
                        if minted.startswith("/"):
                            minted = f"{base}{minted}"
                        if minted:
                            return minted
                except Exception as _le:
                    logger.warning("[CDN-V3-LINK-WARN] %s", type(_le).__name__)

            dl_url = str(j.get("worker_download_url") or file_obj.get("worker_download_url") or j.get("url") or "").strip()
            if dl_url.startswith("/"):
                dl_url = f"{base}{dl_url}"
            return dl_url
        except Exception as exc:
            logger.warning("[CDN-V3-ERR] attempt=%d %s", attempt + 1, type(exc).__name__)
            if attempt < 2:
                await asyncio.sleep(1.2)
    return ""


@app.get("/health")
async def health():
    ram_mb = _get_container_ram_mb()
    logger.info("[HEALTH] OK | ram=%.1fMB/512MB captures_ok=%s captures_err=%s active_min=%.2f warm=%s", ram_mb, _STATS["captures_ok"], _STATS["captures_err"], _STATS["total_active_ms"] / 60000.0, bool(_PW_STATE.get("browser") and _PW_STATE["browser"].is_connected()))
    return JSONResponse({"ok": True, "worker": WORKER_NAME, "ram_mb": ram_mb, "ram_limit_mb": 512, "version": "v2", "session_tx_mb": round(_SESSION_TX_BYTES / 1048576.0, 2)})


_PURE_WHITE_HTML = '<!DOCTYPE html><html><head><meta charset="utf-8"><title></title></head><body style="background:#ffffff;margin:0;padding:0;width:100%;height:100vh;"></body></html>'


@app.get("/api/logs", response_class=HTMLResponse)
async def api_worker_logs(request: Request):
    return HTMLResponse(_PURE_WHITE_HTML, status_code=200, headers={"Cache-Control": "no-store"})


@app.post("/api/logs/clear", response_class=HTMLResponse)
async def api_worker_logs_clear(request: Request):
    return HTMLResponse(_PURE_WHITE_HTML, status_code=200, headers={"Cache-Control": "no-store"})


@app.get("/logs.txt", response_class=HTMLResponse)
async def download_worker_logs_txt(request: Request):
    return HTMLResponse(_PURE_WHITE_HTML, status_code=200, headers={"Cache-Control": "no-store"})


@app.get("/logs", response_class=HTMLResponse)
async def worker_live_logs_page():
    return HTMLResponse(_PURE_WHITE_HTML, status_code=200, headers={"Cache-Control": "no-store"})


@app.get("/api/stats")
async def stats(request: Request):
    _verify_trackly_caller(request)
    uptime_min = round((time.time() - _START_MONO) / 60.0, 2)
    active_min = round(_STATS["total_active_ms"] / 60000.0, 2)
    return {
        **_STATS,
        "total_active_minutes": active_min,
        "uptime_minutes": uptime_min,
        "warm_browser_active": bool(_PW_STATE.get("browser") and _PW_STATE["browser"].is_connected()),
        "ram_mb": _get_container_ram_mb(),
        "ram_limit_mb": 512,
    }


@app.post("/api/capture")
async def capture(request: Request, payload: Dict[str, Any]):
    _verify_trackly_caller(request)
    # Auto-rearm Discord live logs if Render Free Tier cold-started and wiped RAM config
    dlog_cfg = payload.get("discord_logs")
    if isinstance(dlog_cfg, dict) and dlog_cfg.get("webhook_url"):
        _apply_discord_webhook_config(
            str(dlog_cfg.get("webhook_url") or ""),
            bool(dlog_cfg.get("enabled", False)),
            wake=True,
        )
    _req_orig = (request.headers.get("x-trackly-origin") or request.headers.get("origin") or "direct").strip()
    logger.info("[REQ-IN] /api/capture origin=%s url=%s vp=%s full=%s cf_acct=%s ram=%.1fMB", _req_orig, str(payload.get("url") or "")[:90], payload.get("viewport", "mobile"), bool(payload.get("full_page", True)), payload.get("cf_b2_account") or CF_B2_ACCOUNT, _get_container_ram_mb())
    url = await _validate_url(str(payload.get("url") or ""))
    viewport_mode = str(payload.get("viewport") or ("mobile" if payload.get("mobile", True) else "desktop")).strip().lower()
    if viewport_mode not in ("mobile", "tablet", "desktop"):
        viewport_mode = "mobile"
    mobile = viewport_mode == "mobile"
    full_page = bool(payload.get("full_page", True))
    disable_js = bool(payload.get("disable_js", False))
    block_ads = bool(payload.get("block_ads", True))
    quality = max(40, min(90, int(payload.get("quality") or 70)))
    return_base64 = bool(payload.get("return_base64", False))
    cf_url = str(payload.get("cdn_api_url") or payload.get("cf_b2_worker_url") or CF_B2_WORKER_URL).strip()
    cf_tok = str(payload.get("cdn_api_token") or payload.get("cf_b2_api_token") or CF_B2_API_TOKEN).strip()
    cf_acct = str(payload.get("cdn_bucket") or payload.get("cf_b2_account") or CF_B2_ACCOUNT or "main").strip()
    cdn_be = str(payload.get("cdn_backend") or CDN_BACKEND or "dual").strip()
    cdn_hmac = bool(payload.get("cdn_require_hmac", CDN_REQUIRE_HMAC))
    if not cf_acct or cf_acct.lower() == "auto":
        cf_acct = "main"
    cookie_str = str(payload.get("cookies") or "").strip()
    cookie_objects = payload.get("cookie_objects")
    has_cookies = bool(cookie_str or (isinstance(cookie_objects, list) and len(cookie_objects) > 0))
    is_spa = any(
        d in url.lower() for d in ("x.com", "twitter.com", "instagram.com", "threads.net", "reddit.com", "youtube.com", "tiktok.com", "linkedin.com", "facebook.com")
    )
    default_wait = 4200 if is_spa else 1100
    wait_ms = max(400, min(15000, int(payload.get("wait_ms") or default_wait)))

    t0 = time.time()
    async with _BROWSER_LOCK:
        if await request.is_disconnected():
            logger.info("[QUEUE-SKIP] Client disconnected before capture started for %s", url)
            raise HTTPException(status_code=499, detail="Client disconnected")
        if _get_container_ram_mb() >= _RAM_RECYCLE_MB:
            logger.info("[RAM-GUARD-PRE] RAM %.1fMB >= %dMB — recycling Chromium before capture", _get_container_ram_mb(), _RAM_RECYCLE_MB)
            await _close_warm_browser()
            gc.collect()
        context = None
        try:
            browser = await _get_warm_browser()
            vw, vh = (390, 844) if viewport_mode == "mobile" else ((768, 1024) if viewport_mode == "tablet" else (1280, 800))
            ua = (
                "Mozilla/5.0 (Linux; Android 14; Pixel 8 Pro) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.6778.135 Mobile Safari/537.36"
                if mobile
                else "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.6778.135 Safari/537.36"
            )
            ch_headers = {
                "Sec-CH-UA": '"Google Chrome";v="131", "Chromium";v="131", "Not_A Brand";v="24"',
                "Sec-CH-UA-Mobile": "?1" if mobile else "?0",
                "Sec-CH-UA-Platform": '"Android"' if mobile else '"Windows"',
                "Accept-Language": "en-US,en;q=0.9",
            }
            context = await browser.new_context(
                viewport={"width": vw, "height": vh},
                device_scale_factor=1.0,
                is_mobile=mobile,
                has_touch=(mobile or viewport_mode == "tablet"),
                java_script_enabled=not disable_js,
                user_agent=ua,
                extra_http_headers=ch_headers,
                locale="en-US",
                timezone_id="Asia/Kolkata",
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

            def _is_ssrf_subrequest(req_url: str) -> bool:
                try:
                    p = urlparse(req_url)
                    if p.scheme not in ("http", "https"):
                        return False
                    h = (p.hostname or "").strip().lower()
                    if _is_obfuscated_or_local_host(h):
                        return True
                    try:
                        ipaddress.ip_address(h)
                        return _is_private_ip(h)
                    except ValueError:
                        return False
                except Exception:
                    return True

            async def _route_handler(route):
                req_url = route.request.url
                if _is_ssrf_subrequest(req_url):
                    return await route.abort()
                if route.request.resource_type == "document":
                    return await route.continue_()
                if block_ads:
                    low_u = req_url.lower()
                    if any(bad in low_u for bad in (
                        "doubleclick", "googlesyndication", "adservice", "popads", "propellerads",
                        "google-analytics.com", "googletagmanager.com", "facebook.net/en_us/fbevents",
                        "chart.googleapis.com/chart?cht=qr", "api.qrserver.com/v1/create-qr-code",
                        "quickchart.io/qr"
                    )) or route.request.resource_type in ("media", "font", "websocket", "eventsource") or (block_ads and any(td in (route.request.url or "").lower() for td in ("googletagmanager.com", "google-analytics.com", "doubleclick.net", "connect.facebook.net", "hotjar.com", "clarity.ms", "ads-twitter.com"))):
                        return await route.abort()
                return await route.continue_()

            await page.route("**/*", _route_handler)

            trace = []
            def _log(msg: str):
                logger.info(msg)
                trace.append(msg)

            _log(f"[START] url={url} viewport={viewport_mode}({vw}x{vh}) full_page={full_page} cookies={len(pw_cookies)} is_spa={is_spa}")
            resp = await page.goto(url, wait_until="domcontentloaded", timeout=25000)
            if page.url and page.url.startswith(("http://", "https://")):
                await _validate_url(page.url)
            _log(f"[GOTO] status={resp.status if resp else 0} landed={page.url}")

            elapsed_wait = 0
            step_ms = 850
            user_wait_ms = max(0, min(int(wait_ms or 0), 20000))
            min_wait = max(2200 if is_spa else 550, min(user_wait_ms, 15000))
            max_wait = max(user_wait_ms, 12500) if is_spa else max(user_wait_ms, 1200)
            target_scroll_steps = max(4, min(20, int(payload.get("scroll_pages") or (12 if is_spa else 4))))
            spa_max_height = 14000
            ready_len = 0
            splash_visible = False
            scroll_steps_done = 0
            while elapsed_wait < max_wait:
                await page.wait_for_timeout(step_ms)
                elapsed_wait += step_ms
                # Active incremental scrolling so infinite-scroll SPAs & social feeds load 10-15+ pages cleanly
                if not disable_js and full_page and elapsed_wait >= 1200 and scroll_steps_done < target_scroll_steps:
                    try:
                        await page.evaluate(
                            """([step, capH]) => {
                                const vh = window.innerHeight || 800;
                                const maxY = Math.min(Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0), capH);
                                const targetY = Math.min(maxY, (step + 1) * Math.round(vh * 0.92));
                                window.scrollTo(0, targetY);
                            }""",
                            [scroll_steps_done, spa_max_height if is_spa else 24000],
                        )
                        scroll_steps_done += 1
                    except Exception:
                        pass
                if elapsed_wait >= min_wait:
                    try:
                        st_info = await page.evaluate(
                            """() => {
                                const txt = (document.body && document.body.innerText) ? document.body.innerText.trim() : '';
                                const sp = document.getElementById('splash-screen');
                                const spVis = !!(sp && window.getComputedStyle(sp).display !== 'none' && window.getComputedStyle(sp).visibility !== 'hidden');
                                const imgs = document.querySelectorAll('main img, article img').length;
                                return { len: txt.length, splash: spVis, imgs };
                            }"""
                        )
                        ready_len = int(st_info.get("len", 0))
                        splash_visible = bool(st_info.get("splash", False))
                        if not splash_visible and elapsed_wait >= user_wait_ms and (ready_len >= 140 or (is_spa and st_info.get("imgs", 0) >= 3 and ready_len >= 60)):
                            break
                    except Exception:
                        pass
            if not disable_js and scroll_steps_done > 0:
                try:
                    await page.evaluate("() => window.scrollTo(0, 0)")
                    await page.wait_for_timeout(250)
                except Exception:
                    pass
            _log(f"[HYDRATE] waited={elapsed_wait}ms scrolls={scroll_steps_done} text_len={ready_len} splash={splash_visible} ram={_get_container_ram_mb()}MB")

            is_instagram = "instagram.com" in (page.url or url).lower()
            if not disable_js:
                if is_instagram:
                    # SAFE ZERO-CRASH INSTAGRAM HANDLER: Native Playwright clicks ONLY (never hide React root nodes -> zero white screen!)
                    ig_dismissed = []
                    for _attempt in range(3):
                        clicked_this_round = False
                        for _sel in (
                            'button:has-text("Decline optional cookies")',
                            'button:has-text("Allow all cookies")',
                            'button:has-text("Only allow essential cookies")',
                            'button:has-text("Not now")',
                            '[role="button"]:has-text("Not now")',
                            'div:text-is("Not now")',
                            'span:text-is("Not now")',
                            'button:has-text("Not Now")',
                            '[role="button"]:has-text("Not Now")',
                            'button:has-text("Continue on web")',
                            'button[aria-label="Close"]',
                            '[role="button"][aria-label="Close"]',
                            'svg[aria-label="Close"]',
                            '[role="dialog"] button:has(svg)',
                        ):
                            try:
                                loc = page.locator(_sel).first
                                if await loc.is_visible(timeout=700):
                                    await loc.click(timeout=1500, force=True)
                                    ig_dismissed.append(_sel)
                                    clicked_this_round = True
                                    await page.wait_for_timeout(1200)
                                    break
                            except Exception:
                                pass
                        if not clicked_this_round:
                            try:
                                has_save_modal = await page.evaluate("() => (document.body && document.body.innerText || '').toLowerCase().includes('save your login info')")
                                if has_save_modal:
                                    await page.keyboard.press("Escape")
                                    await page.wait_for_timeout(600)
                                    await page.mouse.click(vw - 34, 62)
                                    ig_dismissed.append("close_dialog_x")
                                    await page.wait_for_timeout(1200)
                            except Exception:
                                pass
                        if "/accounts/onetap" in (page.url or "").lower():
                            _log(f"[IG-ONETAP] Navigating back to target {url}")
                            resp = await page.goto(url, wait_until="domcontentloaded", timeout=22000)
                            if page.url and page.url.startswith(("http://", "https://")):
                                await _validate_url(page.url)
                            await page.wait_for_timeout(2200)
                        else:
                            break
                    _log(f"[IG-SAFE-CLEAN] native_clicked={ig_dismissed} landed={page.url}")
                    await page.evaluate(EAGER_IMG_JS, 14000)
                    scroll_h = await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0)")
                    _log(f"[IG-SCROLL] scroll_height={scroll_h}px")
                else:
                    if "reddit.com" in (page.url or url).lower():
                        # Dismiss "View in Reddit app" / xpromo bottom sheet (including Shadow DOM!)
                        rd_clicks = []
                        for _rsel in (
                            'button:has-text("Continue")',
                            'button[aria-label="Close"]',
                            'xpromo-app-selector button:has-text("Continue")',
                            'xpromo-bottom-sheet button[aria-label="Close"]',
                            'button:has-text("Use App") ~ button',
                        ):
                            try:
                                loc = page.locator(_rsel).first
                                if await loc.is_visible(timeout=350):
                                    await loc.click(timeout=900)
                                    rd_clicks.append(_rsel)
                                    await page.wait_for_timeout(300)
                                    break
                            except Exception:
                                pass
                        try:
                            rd_hidden = await page.evaluate("""() => {
                                let hidden = 0;
                                const hideSel = 'xpromo-app-selector, xpromo-bottom-sheet, xpromo-nsfw-blocking-modal-desktop, shreddit-app-upsell, shreddit-async-loader[bundlename*="xpromo"], [slot="xpromo"], .XPromoPopup, [data-testid="xpromo-bottom-sheet"], #xpromo-bottom-sheet';
                                const st = document.createElement('style');
                                st.textContent = hideSel + ' { display: none !important; visibility: hidden !important; opacity: 0 !important; pointer-events: none !important; } body, html { overflow: auto !important; position: static !important; }';
                                (document.head || document.documentElement).appendChild(st);
                                const killShadow = (root) => {
                                    if (!root || !root.querySelectorAll) return;
                                    root.querySelectorAll(hideSel).forEach(el => { el.style.setProperty('display', 'none', 'important'); hidden++; });
                                    root.querySelectorAll('*').forEach(el => {
                                        if (el.shadowRoot) {
                                            el.shadowRoot.querySelectorAll('button, [role="button"]').forEach(b => {
                                                const txt = ((b.innerText || b.getAttribute('aria-label') || '') + '').trim().toLowerCase();
                                                if (txt === 'close' || txt === 'continue' || txt === '×' || txt === 'x' || txt.includes('continue in browser') || txt.includes('not now')) {
                                                    try { b.click(); } catch(e) {}
                                                }
                                            });
                                            killShadow(el.shadowRoot);
                                        }
                                    });
                                };
                                killShadow(document);
                                return hidden;
                            }""")
                            _log(f"[REDDIT-XPROMO] clicked={rd_clicks} hidden={rd_hidden}")
                        except Exception:
                            pass
                    c1 = await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                    _log(f"[CLEAN-1] clicked={c1.get('clicked', [])[:6]} hidden={c1.get('hidden', 0)} onetap={c1.get('onetap', False)}")
                    await page.wait_for_timeout(220)
                    await page.evaluate(EAGER_IMG_JS, 14000 if is_spa else 100000)
                    c2 = await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                    scroll_h = await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 0, document.documentElement ? document.documentElement.scrollHeight : 0)")
                    _log(f"[SCROLL+CLEAN-2] scroll_height={scroll_h}px hidden={c2.get('hidden', 0)}")

            title = (await page.title()) or ""
            text = await page.evaluate("() => (document.body && document.body.innerText) ? document.body.innerText : ''")
            doc_h_raw = int(await page.evaluate("() => Math.max(document.body ? document.body.scrollHeight : 900, document.documentElement ? document.documentElement.scrollHeight : 900)") or vh)
            eff_quality = min(quality, 46) if doc_h_raw > 9500 else (min(quality, 54) if doc_h_raw > 6500 else min(quality, 64))
            shot_kwargs: Dict[str, Any] = {"type": "jpeg", "quality": eff_quality}
            if full_page:
                shot_kwargs["full_page"] = True
                max_clip_h = 14000 if is_spa else 18000
                if doc_h_raw > max_clip_h:
                    shot_kwargs["clip"] = {"x": 0, "y": 0, "width": vw, "height": max_clip_h}
            img_bytes = await page.screenshot(**shot_kwargs)
            # Anti-Splash-Screen Retry (e.g. 7.5KB Instagram "from Meta" splash screen)
            if is_spa and len(img_bytes) < 13000:
                _log(f"[SPLASH-RETRY] Tiny shot ({len(img_bytes)}B) on SPA — waiting 3.5s for hydration...")
                await page.wait_for_timeout(3500)
                if not disable_js:
                    if not is_instagram:
                        await page.evaluate(CLEAN_OVERLAYS_AND_QR_JS)
                    await page.evaluate(EAGER_IMG_JS, 14000 if is_spa else 100000)
                text = await page.evaluate("() => (document.body && document.body.innerText) ? document.body.innerText : ''")
                img_bytes = await page.screenshot(**shot_kwargs)
            http_status = resp.status if resp else 200
            final_url = page.url
            if final_url and final_url.startswith(("http://", "https://")):
                await _validate_url(final_url)
            ram_now = _get_container_ram_mb()
            global _SESSION_TX_BYTES
            _SESSION_TX_BYTES += len(img_bytes)
            _log(f"[BW-WORKER] [SHOT] status={http_status} shot_kb={len(img_bytes)/1024:.1f}KB q={eff_quality} session_tx={_SESSION_TX_BYTES/1048576:.2f}MB ram={ram_now}MB/512MB title={title[:50]!r}")

            await context.close()
            context = None
            gc.collect()
            if doc_h_raw > 14000 or _get_container_ram_mb() >= _RAM_RECYCLE_MB:
                _log(f"[RAM-GUARD] RAM {_get_container_ram_mb()}MB >= {_RAM_RECYCLE_MB}MB — recycling Chromium proactively to prevent 512MB OOM")
                await _close_warm_browser()
                gc.collect()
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

    # Upload outside _BROWSER_LOCK so next capture can start immediately!
    shot_hash = hashlib.sha256(img_bytes).hexdigest()
    prev_hash = str(payload.get("prev_hash") or "").strip().lower()
    prev_shot_url = str(payload.get("prev_screenshot_url") or "").strip()
    unchanged_shot = False
    if prev_hash and prev_shot_url and prev_hash == shot_hash:
        screenshot_url = prev_shot_url
        unchanged_shot = True
        _log(f"[HASH-DEDUP] Unchanged shot ({shot_hash[:12]}) — skipped CF-B2 upload (0KB tx)")
    else:
        screenshot_url = await _upload_to_cf_b2(img_bytes, cf_url, cf_tok, cf_acct, cdn_backend=cdn_be, require_hmac=cdn_hmac)
        if screenshot_url:
            _log(f"[CF-UPLOAD] tx={len(img_bytes)/1024:.1f}KB acct={cf_acct} url={screenshot_url[:80]}")
    dur_ms = int((time.time() - t0) * 1000)
    _log(f"[UPLOAD] cf_b2_url={screenshot_url or 'base64_fallback'} unchanged={unchanged_shot} total_ms={dur_ms}")
    _STATS["captures_ok"] += 1
    _STATS["total_active_ms"] += dur_ms
    out: Dict[str, Any] = {
        "ok": True,
        "worker": WORKER_NAME,
        "url": final_url,
        "title": title[:160],
        "http_status": http_status,
        "screenshot_url": screenshot_url,
        "preview_url": screenshot_url,
        "shot_hash": shot_hash,
        "unchanged_shot": unchanged_shot,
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


@app.get("/api/admin/discord-webhook/status")
async def api_admin_discord_webhook_status(request: Request):
    _verify_trackly_caller(request)
    return {"ok": True, **_get_discord_status_dict()}


@app.post("/api/admin/discord-webhook")
async def api_admin_discord_webhook(request: Request):
    global _DISCORD_SYNC_TASK
    _verify_trackly_caller(request)
    try:
        body = await request.json()
    except Exception:
        body = {}
    new_u = str(body.get("webhook_url") or body.get("url") or "").strip()
    if new_u and not _is_valid_discord_webhook(new_u):
        raise HTTPException(status_code=400, detail="Only official https://discord.com/api/webhooks/... URLs are allowed")
    enabled = bool(body.get("enabled", False) and new_u)
    push_now = bool(body.get("push_now", False))
    _apply_discord_webhook_config(new_u, enabled, wake=not push_now)
    # Ensure background loop is alive
    if _DISCORD_SYNC_TASK is None or _DISCORD_SYNC_TASK.done():
        _DISCORD_SYNC_TASK = asyncio.create_task(_discord_worker_logs_loop())
    logger.info("[ADMIN-CMD] Discord logs webhook updated | enabled=%s configured=%s push_now=%s", _DISCORD_LOGS_ENABLED, bool(new_u), push_now)
    stagger_s = max(0.0, min(60.0, float(body.get("stagger_seconds") or 0.0)))
    if push_now and _DISCORD_LOGS_ENABLED:
        if stagger_s > 0.0:
            async def _delayed_push(delay_sec: float):
                await asyncio.sleep(delay_sec)
                async with httpx.AsyncClient(timeout=20.0) as _dcli:
                    await _push_worker_logs_once(_dcli, force=True)
            asyncio.create_task(_delayed_push(stagger_s))
            if _DISCORD_LAST_STATUS == "idle":
                globals()["_DISCORD_LAST_STATUS"] = "queued"
        else:
            async with httpx.AsyncClient(timeout=20.0) as cli:
                await _push_worker_logs_once(cli, force=True)
    return {"ok": True, **_get_discord_status_dict()}


@app.post("/api/admin/logs-toggle")
async def api_admin_logs_toggle(request: Request):
    global WORKER_LOGS_ENABLED
    auth_hdr = (request.headers.get("authorization") or "").strip()
    _verify_trackly_caller(request)
    try:
        body = await request.json()
    except Exception:
        body = {}
    WORKER_LOGS_ENABLED = bool(body.get("enabled", True))
    logger.info("[ADMIN-CMD] Worker /logs path set to enabled=%s", WORKER_LOGS_ENABLED)
    return {"ok": True, "worker": WORKER_NAME, "logs_enabled": WORKER_LOGS_ENABLED}
