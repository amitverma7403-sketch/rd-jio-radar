"""
dashboard.py - the private web dashboard. Started by tracker.py (same process), so it shows the live state.
Login: DASH_PASSWORD in .env. Without a password it only opens on this computer (127.0.0.1).
"""
import hashlib
import hmac
import json
import os
import re
import secrets
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlsplit

import tracker as T
from shops import LOCATIONS, ShopError

HERE = os.path.dirname(os.path.abspath(__file__))
PAGE = open(os.path.join(HERE, "dashboard.html"), encoding="utf-8").read()


def overview(E):
    db = E.db
    st = {k: dict(c.stats, rest=max(0, int(c.rest_until - time.time())), proxy=bool(c.proxy), speed=round(c.rps * c.factor, 1), limit=c.rps) for k, c in E.clients.items()}
    return {"phones": E.phones, "paused": E.paused, "round": E.round, "shops": st, "up": int(time.time() - E.started), "names": T.SHOP,
            "telegram": {w: all(T.tg_target(w)[:2]) for w in T.SHOP},
            "n": {"products": db.one("SELECT COUNT(*) n FROM products WHERE auto=0")["n"], "phones": db.one("SELECT COUNT(*) n FROM products WHERE auto=1")["n"], "cats": db.one("SELECT COUNT(*) n FROM products WHERE auto=2")["n"], "active": db.one("SELECT COUNT(*) n FROM products WHERE active=1")["n"],
                  "stock": db.one("SELECT COUNT(DISTINCT pid) n FROM state WHERE available=1")["n"], "alerts": db.one("SELECT COUNT(*) n FROM alerts WHERE at>?", time.time() - 86400)["n"],
                  "drops": db.one("SELECT COUNT(*) n FROM alerts WHERE kind='drop' AND at>?", time.time() - 86400)["n"], "quick": db.one("SELECT COUNT(DISTINCT id) n FROM quick")["n"],
                  "lists": db.one("SELECT COUNT(*) n FROM lists")["n"], "crawled": db.one("SELECT COALESCE(SUM(items),0) n FROM lists")["n"]}}


def products(E, kind="own", q="", shop="", pick=""):
    """kind=own: the person's products. kind=phones: the 5G tracker, kind=cats: products of whole categories, 60 at a time, in stock first."""
    cond, args = "auto=0", []
    if kind in ("phones", "cats"):
        cond, args = f"auto={1 if kind == 'phones' else 2} AND title LIKE ?" + (" AND shop=?" if shop in ("rd", "jm") else ""), [f"%{q}%"] + ([shop] if shop in ("rd", "jm") else [])
        live = {r["pid"] for r in E.db.all("SELECT DISTINCT pid FROM state WHERE available=1")}
        ps = sorted(E.products(cond, *args), key=lambda p: p["id"] not in live)[:60]
    else:
        ps = E.products(cond)
    if pick and pick not in {p["id"] for p in ps}:
        ps += E.products("id=?", pick)
    offers = {o["pid"]: o for o in E.db.all(f"SELECT * FROM offers WHERE pid IN ({','.join('?' * len(ps))})", *[p["id"] for p in ps])}
    out, st, best = [], {}, {(b["pid"], b["way"]): b for b in E.db.all("SELECT * FROM best")}
    for s in E.db.all(f"SELECT * FROM state WHERE pid IN ({','.join('?' * len(ps))}) ORDER BY available DESC, price", *[p["id"] for p in ps]):
        st.setdefault((s["pid"], s["way"]), []).append(s)
    for p in ps:
        ways = []
        for w in p["ways"]:
            rows = st.get((p["id"], w), [])
            live = [r for r in rows if r["available"]]
            b = best.get((p["id"], w)) or {}
            prices = [r["price"] for r in (live or rows) if r["price"]]
            ways.append({"way": w, "live": len(live), "of": len(rows), "price": min(prices, default=None), "mrp": next((r["mrp"] for r in rows if r["mrp"]), None), "low": b.get("low"), "low_at": b.get("low_at"),
                         "rows": [{"pin": r["pin"], "name": T.place_name(r["pin"]), "ok": r["available"], "price": r["price"], "qty": r["qty"] if w != "rd" else None, "when": r["delivery"], "store": r["store"], "since": r["since"], "at": r["checked"]} for r in rows[:200]]})
        out.append({k: p[k] for k in ("id", "shop", "title", "image", "url", "aff", "pins", "target", "active", "checked", "error")} | {"ways": ways, "offers": [o for o in json.loads((offers.get(p["id"]) or {}).get("data") or "[]") if not o.get("gone")], "offers_at": (offers.get(p["id"]) or {}).get("at"), "offers_error": (offers.get(p["id"]) or {}).get("error")})
    return out


def where(E, sid):
    s = E.db.one("SELECT * FROM scans WHERE id=?", sid) if sid else None
    scans = E.db.all("SELECT s.*, p.title, p.image FROM scans s LEFT JOIN products p ON p.id=s.pid ORDER BY s.id DESC LIMIT 30")
    if not s:
        return {"scans": scans}
    rows = E.db.all("SELECT pin, city, available ok, price, qty, delivery, store, note FROM hits WHERE scan=? ORDER BY available DESC, city, pin", s["id"])
    for r in rows:
        r["area"] = (LOCATIONS.get(r["pin"]) or [0, 0, ""])[2]
    return {"scans": scans, "scan": s, "rows": rows}


def action(E, a, b):
    """Every button of the dashboard. Returns a small dict; raises ValueError with a message for the person."""
    if a == "add":
        p, new = E.add(b.get("url"))
        return {"id": p["id"], "new": new}
    if a == "edit":
        kw = {}
        if "pins" in b:
            kw["pins"], bad = T.read_pins(b["pins"])
            if bad:
                raise ValueError("Not understood: " + ", ".join(bad[:5]) + ". Use 6-digit pincodes or a city name.")
        if "ways" in b:
            kw["ways"] = list(b["ways"])
        if "target" in b:
            v = re.sub(r"[^\d.]", "", str(b["target"] or ""))
            kw["target"] = float(v) if v else None
        if "active" in b:
            kw["active"] = bool(b["active"])
        E.edit(b["id"], **kw)
        return {}
    if a == "delete":
        E.delete(b["id"])
        return {}
    if a == "check":
        p = E.product(b["id"])
        if not p:
            raise ValueError("Product not found.")
        E.check([p])
        err = E.product(b["id"])["error"]
        if err:
            raise ValueError("Not checked: " + err)
        return {}
    if a == "scan":
        return {"id": E.scan(b["id"], b["way"], b.get("scope"))}
    if a == "scan_stop":
        E.stop_scan.add(int(b["id"]))
        return {}
    if a == "scan_send":
        s = E.db.one("SELECT * FROM scans WHERE id=?", int(b["id"]))
        ok, wait = T.tg_group(s["way"], E.scan_text(s["id"]))
        if not ok:
            raise ValueError("Telegram did not take the message. Check the bot token and chat id in .env.")
        return {}
    if a == "track_hits":                                   # track the product at the places where the search found it
        s = E.db.one("SELECT * FROM scans WHERE id=?", int(b["id"]))
        pins = [r["pin"] for r in E.db.all("SELECT pin FROM hits WHERE scan=? AND available=1 ORDER BY city LIMIT 200", s["id"])]
        E.edit(s["pid"], pins=pins, active=True)
        return {"n": len(pins)}
    if a == "list_add":
        return {"id": E.add_list(b.get("url"))}
    if a == "proxy_add":
        who = [k for k in ("rd", "jm") if b.get("shop") in (k, "both")]
        return {"n": E.proxy_add(b.get("text"), who)}
    if a in ("proxy_on", "proxy_del", "proxy_test"):
        k = "rd" if b.get("shop") == "rd" else "jm"
        if a == "proxy_test":
            good, n = E.proxy_test(k)
            return {"good": good, "n": n}
        x = E.px[k]
        if a == "proxy_on":
            if b.get("on") and not x["list"]:
                raise ValueError("Add a proxy first.")
            x["on"] = bool(b.get("on"))
        elif b.get("id") == "failed":
            x["list"] = [u for u in x["list"] if not (E.tested[k].get(T.pid(u)) or {}).get("error")]
        elif b.get("id") == "all":
            x["list"] = []
        else:
            x["list"] = [u for u in x["list"] if T.pid(u) != b.get("id")]
        x["on"] = x["on"] and bool(x["list"])
        E.save_proxies(k)
        return {}
    if a == "phones":
        if not b.get("on"):
            E.phones_on(None)
            return {}
        pins, bad = T.read_pins(b.get("pins"))
        if bad:
            raise ValueError("Not understood: " + ", ".join(bad[:5]))
        errors = E.phones_on(pins)
        if len(errors) == 2:
            raise ValueError("; ".join(f"{k}: {v}" for k, v in errors.items()))
        return {"note": "; ".join(f"{k}: {v}" for k, v in errors.items())}
    if a == "crawl":
        n = E.crawl("rd" if b.get("shop") == "rd" else "jm", list(b.get("urls") or [])[:3000])
        return {"n": n}
    if a == "crawl_all":
        return {"n": E.crawl_all("rd" if b.get("shop") == "rd" else "jm")}
    if a == "export":
        got = E.export()
        if not got:
            raise ValueError(" ".join(E.export_note) or "Nothing is crawled yet.")
        return {"n": sum(n for _, n in got), "folder": os.path.dirname(got[0][0]), "note": " ".join(E.export_note)}
    if a == "list_track":
        return {"n": E.track_list(int(b["id"]), b.get("on")), "max": E.CATEGORY_MAX}
    if a == "crawl_on":
        E.crawl_on(b.get("on"))
        return {}
    if a == "list_now":
        E.db.run("UPDATE lists SET active=1, error=NULL, tried=NULL, checked=CASE WHEN checked IS NULL THEN NULL ELSE 1 END WHERE id=?", int(b["id"]))
        E.wake_lists.set()
        return {}
    if a == "lists_all":                                    # deselect all / select all / delete all
        if b.get("do") == "delete":
            E.db.run("DELETE FROM list_items")
            E.db.run("DELETE FROM lists")
            E.drop_untracked()
        else:
            E.db.run("UPDATE lists SET active=?", int(b.get("do") == "on"))
            E.wake_lists.set()
        return {}
    if a == "uncrawl":
        r = E.db.one("SELECT id FROM lists WHERE url=?", b.get("url"))
        return action(E, "list_delete", {"id": r["id"]}) if r else {}
    if a == "offers":
        p = E.product(b["id"])
        if not p:
            raise ValueError("Product not found.")
        E.check_offers(p)
        return {}
    if a == "list_edit":
        E.db.run("UPDATE lists SET active=? WHERE id=?", int(bool(b["active"])), int(b["id"]))
        return {}
    if a == "list_delete":
        E.db.run("DELETE FROM list_items WHERE list=?", int(b["id"]))
        E.db.run("DELETE FROM lists WHERE id=?", int(b["id"]))
        E.drop_untracked()
        return {}
    if a == "settings":
        for k, v in b.items():
            if k in T.SETTINGS:
                try:
                    E.set(k, v)
                except (TypeError, ValueError):
                    raise ValueError(f"{T.SETTINGS[k][3]}: enter a number.")
        return {}
    if a == "pause":
        E.pause(b.get("on"))
        return {}
    if a == "tg_test":
        w = b["way"]
        ok, wait = T.tg_group(w, f"✅ Test from Jio Radar: {T.SHOP[w]} alerts arrive here.")
        if not ok:
            raise ValueError("Not sent. Check the bot token, chat id and topic id in .env; the reason is on the Logs page.")
        return {}
    raise ValueError("Unknown action.")


def read(E, path, q):
    g = lambda k, d="": (q.get(k) or [d])[0]  # noqa: E731
    if path == "overview":
        return overview(E)
    if path == "products":
        return products(E, g("kind", "own"), g("q"), g("shop"), g("pick"))
    if path == "history":
        return E.db.all("SELECT way, at, price FROM prices WHERE pid=? ORDER BY at", g("id"))[-1000:]
    if path == "where":
        return where(E, int(g("id", "0") or 0))
    if path == "quick":
        return E.db.all("SELECT * FROM quick ORDER BY city, name")
    if path == "alerts":
        return E.db.all("SELECT * FROM alerts ORDER BY id DESC LIMIT 200")
    if path == "lists":
        return {"on": E.crawling, "busy": list(E.busy.values()), "lists": E.db.all("SELECT * FROM lists ORDER BY id DESC"),
                "drops": E.db.all("SELECT i.*, l.shop, l.name FROM list_items i JOIN lists l ON l.id=i.list WHERE i.prev IS NOT NULL AND i.price<i.prev ORDER BY i.changed DESC LIMIT 200")}
    if path == "proxy":
        out, now = {}, time.time()
        for k, x in E.px.items():
            live = {p["url"]: p for p in list(E.clients[k].plist)}
            out[k] = {"on": x["on"], "rows": [{"id": T.pid(u), "label": T.shops.proxy_label(u), "ok": live.get(u, {}).get("ok", 0), "bad": live.get(u, {}).get("bad", 0), "error": live.get(u, {}).get("error", ""),
                                               "rest": max(0, int(live.get(u, {}).get("rest", 0) - now)), "test": E.tested[k].get(T.pid(u))} for u in x["list"]]}
        return out
    if path == "cats":
        shop, have = "rd" if g("shop") == "rd" else "jm", {r["url"] for r in E.db.all("SELECT url FROM lists")}
        try:
            return {"rows": [dict(c, on=c["url"] in have) for c in E.categories(shop, g("fresh") == "1")]}
        except ShopError as e:
            return {"rows": [], "error": f"{T.SHOP[shop]} did not give its category list: {e}"}
    if path == "items":                                     # everything the crawler has seen, biggest discount first
        like, cond = f"%{g('q')}%", "" if g("shop") not in ("rd", "jm") else f" AND l.shop='{g('shop')}'"
        return E.db.all(f"SELECT i.slug, i.title, i.url, i.image, i.price, i.mrp, MIN(i.low) low, i.seen, l.shop, l.name FROM list_items i JOIN lists l ON l.id=i.list WHERE i.title LIKE ?{cond} "
                        "GROUP BY l.shop, i.slug ORDER BY CASE WHEN i.mrp>i.price THEN (i.mrp-i.price)/i.mrp ELSE 0 END DESC LIMIT 200", like)
    if path == "settings":
        return [{"k": k, "v": E.get(k), "min": s[1], "max": s[2], "label": s[3], "hint": s[4]} for k, s in T.SETTINGS.items()]
    if path == "cities":
        n = {}
        for r in LOCATIONS.values():
            n[r[1]] = n.get(r[1], 0) + 1
        return sorted(n.items(), key=lambda x: (-x[1], x[0]))
    if path == "logs":
        return list(T.LOG)[-600:]
    return None


def serve(E):
    password, key = T.env("DASH_PASSWORD"), secrets.token_bytes(32)
    host, port = T.env("DASH_HOST", "127.0.0.1"), int(T.env("DASH_PORT", "8095"))
    if not password and host not in ("127.0.0.1", "localhost"):
        T.log("[dashboard] DASH_PASSWORD is empty, so the dashboard only opens on this computer")
        host = "127.0.0.1"
    token = lambda: hmac.new(key, hashlib.sha256(password.encode()).digest(), hashlib.sha256).hexdigest()  # noqa: E731
    fails = {}

    class H(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *a):
            pass

        def out(self, code, body, ctype="application/json", extra=()):
            b = body.encode() if isinstance(body, str) else json.dumps(body, ensure_ascii=False).encode()
            self.send_response(code)
            for k, v in (("Content-Type", ctype + "; charset=utf-8"), ("Content-Length", str(len(b))), ("Cache-Control", "no-store"), ("X-Frame-Options", "SAMEORIGIN"), ("X-Content-Type-Options", "nosniff"), *extra):
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(b)

        def authed(self):
            m = re.search(r"(?:^|;\s*)jr=([0-9a-f]{64})", self.headers.get("Cookie") or "")
            return not password or bool(m and hmac.compare_digest(m.group(1), token()))

        def do_GET(self):
            u = urlsplit(self.path)
            if u.path == "/":
                return self.out(200, PAGE, "text/html")
            if u.path.startswith("/api/"):
                if not self.authed():
                    return self.out(401, {"error": "login"})
                try:
                    d = read(E, u.path[5:], parse_qs(u.query))
                except Exception as e:
                    T.log(f"[error] dashboard {u.path}: {e!r}")
                    return self.out(500, {"error": "Something went wrong. Details are on the Logs page."})
                return self.out(404, {"error": "not found"}) if d is None else self.out(200, d)
            self.out(404, {"error": "not found"})

        def do_POST(self):
            n = int(self.headers.get("Content-Length") or 0)
            raw = self.rfile.read(min(n, 1_000_000))
            if self.headers.get("X-Radar") != "1":            # another website can't send this header
                return self.out(403, {"error": "refused"})
            try:
                b = json.loads(raw or b"{}")
            except ValueError:
                return self.out(400, {"error": "bad request"})
            if self.path == "/login":
                ip = self.headers.get("X-Real-IP") if self.client_address[0] == "127.0.0.1" else self.client_address[0]
                f = fails.setdefault(ip, [0, 0])
                if f[0] >= 5 and time.time() - f[1] < 300:
                    return self.out(429, {"error": "Too many wrong passwords. Wait 5 minutes."})
                if password and hmac.compare_digest(str(b.get("password") or "").encode(), password.encode()):
                    fails.pop(ip, None)
                    return self.out(200, {"ok": 1}, extra=[("Set-Cookie", f"jr={token()}; Path=/; HttpOnly; SameSite=Strict; Max-Age=2592000")])
                fails[ip] = [f[0] + 1 if time.time() - f[1] < 300 else 1, time.time()]
                return self.out(401, {"error": "Wrong password."})
            if not self.authed():
                return self.out(401, {"error": "login"})
            try:
                return self.out(200, {"ok": 1, **action(E, self.path.replace("/api/", "", 1), b)})
            except (ValueError, ShopError) as e:
                return self.out(422, {"error": str(e)})
            except Exception as e:
                T.log(f"[error] {self.path}: {e!r}")
                return self.out(500, {"error": "Something went wrong. Details are on the Logs page."})

    s = ThreadingHTTPServer((host, port), H)
    s.daemon_threads = True
    T.log(f"[dashboard] http://{host}:{port}")
    s.serve_forever()
