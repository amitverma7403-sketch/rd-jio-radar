"""
shops.py - everything that talks to Reliance Digital and JioMart / JioMart Quick. Plain API calls, no browser.

Both sites run on Fynd. Each call carries a signature made from the current time; fp_headers() makes a new one per request
(the way Fynd's public SDK does), so nothing is copied from the browser and nothing expires.

  Reliance Digital : sizes call = article id + real selling price + MRP (one price for all India)
                     inventory call = can it be delivered to this pincode
  JioMart          : one price call per pincode, for many products at once (courier delivery)
  JioMart Quick    : map position -> the Quick stores that deliver there -> the same price call with those stores
"""
import base64
import hashlib
import hmac
import json
import os
import re
import threading
import time
from urllib.parse import parse_qs, parse_qsl, quote, unquote, urlencode, urlsplit

from curl_cffi import requests as cffi

RD, JM = "https://www.reliancedigital.in", "https://www.jiomart.com"
RD_BEARER = "NjQ1YTA1Nzg3NWQ4YzQ4ODJiMDk2ZjdlOl9fLU80NC00aQ=="                    # the websites' own public app ids
JM_BEARER = base64.b64encode(b"685945f46c8c7aee3f3af605:TpKw7wD9h").decode()
HERE = os.path.dirname(os.path.abspath(__file__))
LOCATIONS = {r[0]: r for r in json.load(open(os.path.join(HERE, "locations.json"), encoding="utf-8"))}      # pincode -> [pincode, city, area, lat, lon]


class ShopError(Exception):
    """The shop did not give a usable answer (network, block, odd reply). Never means 'out of stock'."""


def fp_headers(method, url, body="", sdk="1.9.5-5", now=None):
    u = urlsplit(url)
    date = time.strftime("%Y%m%dT%H%M%SZ", time.gmtime(now))
    path = re.sub(r"/{2,}", "/", "/".join(quote(unquote(p), safe="!'()*-._~") for p in u.path.split("/")))
    query = "&".join(f"{k}={v}" for k, v in sorted(parse_qsl(u.query, keep_blank_values=True)))
    signed = {"host": u.netloc, "x-fp-date": date, "x-fp-sdk-version": sdk}
    canon = "\n".join([method, path, query, "".join(f"{k}:{v}\n" for k, v in signed.items()), ";".join(signed), hashlib.sha256(body.encode()).hexdigest()])
    sig = hmac.new(b"1234567", f"{date}\n{hashlib.sha256(canon.encode()).hexdigest()}".encode(), hashlib.sha256).hexdigest()
    return {"x-fp-date": date, "x-fp-sdk-version": sdk, "x-fp-signature": "v1.1:" + sig}


def num(v):
    try:
        x = float(v)
        return int(x) if x == int(x) else x
    except (TypeError, ValueError, OverflowError):
        return None


def low(x):
    """12 / {"min": 12, "max": 15} -> 12"""
    return num(x.get("min") if isinstance(x, dict) else x)


def find(obj, key):
    if isinstance(obj, dict):
        if key in obj:
            return obj[key]
        obj = list(obj.values())
    if isinstance(obj, list):
        for v in obj:
            r = find(v, key)
            if r is not None:
                return r
    return None


def compact(o):
    return json.dumps(o, separators=(",", ":"), ensure_ascii=True)


def parse_link(text):
    """Any text with a link in it -> {shop: rd|jm, kind: product|list, slug, url, quick} or None."""
    m = re.search(r"https?://[^\s<>\"']+", text or "")
    if not m:
        return None
    url = m.group(0).rstrip(".,);]")
    u = urlsplit(url)
    host = (u.hostname or "").lower()
    shop = "rd" if host == "reliancedigital.in" or host.endswith(".reliancedigital.in") else "jm" if host == "jiomart.com" or host.endswith(".jiomart.com") else None
    if not shop:
        return None
    parts = [p for p in u.path.split("/") if p]
    base = RD if shop == "rd" else JM
    if len(parts) >= 2 and parts[0] == "product":
        slug = re.sub(r"[^A-Za-z0-9_\-]", "", parts[1])
        return {"shop": shop, "kind": "product", "slug": slug, "url": f"{base}/product/{slug}"} if slug else None
    if len(parts) >= 2 and parts[0] == "collection":
        slug = re.sub(r"[^A-Za-z0-9_\-]", "", parts[1])
        return {"shop": shop, "kind": "list", "slug": slug, "url": f"{base}/collection/{slug}"}
    if parts[:1] == ["products"] and u.query:
        return {"shop": shop, "kind": "list", "slug": "", "url": f"{base}/products?{u.query}"}
    return None


def read_proxy(line):
    """http://user:pass@host:port, socks5://..., user:pass@host:port, host:port or host:port:user:pass -> one full address. ValueError if it is none of them."""
    t = str(line or "").strip()
    m = re.match(r"^(https?|socks5h?|socks4)://", t, re.I)
    scheme, rest = (m.group(1).lower(), t[m.end():]) if m else ("http", t)
    rest = rest.rstrip("/")
    if re.match(r"[A-Za-z0-9.\-]+:\d{1,5}:[^:@]+:.", rest):
        host, port, user, pw = rest.split(":", 3)
        login, addr = f"{user}:{pw}", f"{host}:{port}"
    else:
        login, _, addr = rest.rpartition("@")
    a = re.fullmatch(r"([A-Za-z0-9.\-]+):(\d{1,5})", addr)
    if not a or not 0 < int(a.group(2)) < 65536 or re.search(r"\s", rest):
        raise ValueError
    if login:
        user, _, pw = login.partition(":")
        login = quote(unquote(user), safe="") + ":" + quote(unquote(pw), safe="") + "@"
    return f"{scheme}://{login}{addr}"


def proxy_label(p):
    """What may be shown on a page: never the password."""
    login, _, addr = p.split("://", 1)[1].rpartition("@")
    user = unquote(login.split(":")[0])
    return f"{p.split('://')[0]}://{user[:4] + '…@' if user else ''}{addr}"


class Client:
    """Shared by both shops: one connection per worker thread, one speed limit per shop, a short rest after a block."""

    def __init__(self, name, rps=8.0, proxy="", timeout=20, log=print):
        self.name, self.rps, self.timeout, self.log = name, rps, timeout, log
        self.plist, self.turn = [], 0
        self.lock, self.local, self.next_at, self.rest_until, self.blocks = threading.Lock(), threading.local(), 0.0, 0.0, 0
        self.factor, self.wave = 1.0, 0.0                      # factor: 1 = full speed; halves when the shop refuses, climbs back slowly
        self.stats = {"ok": 0, "errors": 0, "blocked": 0, "ms": 0, "last_error": "", "last_ok": 0}
        self.set_proxies([proxy] if proxy else [])

    @property
    def proxy(self):
        return self.plist[0]["url"] if self.plist else ""

    def set_proxies(self, urls):
        """The new list counts from the next request on. Speed and rest start fresh, because the shop now sees another address."""
        with self.lock:
            old = {p["url"]: p for p in self.plist}
            self.plist = [old.get(u) or {"url": u, "ok": 0, "bad": 0, "row": 0, "rest": 0.0, "error": ""} for u in urls]
            self.factor, self.rest_until, self.blocks, self.next_at = 1.0, 0.0, 0, 0.0

    def _pick(self):
        """This worker's proxy: it keeps the same one while it works, else takes the next that is not resting. None = no proxy is used.
        When all of them rest, the one that is ready first is taken: never the computer's own address."""
        with self.lock:
            mine, now = getattr(self.local, "p", None), time.time()
            if not self.plist:
                return None
            if mine is not None and mine["rest"] <= now and any(mine is p for p in self.plist):
                return mine
            for _ in self.plist:
                self.turn += 1
                p = self.plist[self.turn % len(self.plist)]
                if p["rest"] <= now:
                    return p
            return min(self.plist, key=lambda p: p["rest"])

    def _proxy_result(self, p, err=""):
        if p is None:
            return
        with self.lock:
            if not err:
                p["ok"] += 1; p["row"] = 0
            else:
                p["bad"] += 1; p["row"] += 1; p["error"] = err
                if p["row"] >= 3:                             # three failures in a row: this one rests, the others go on
                    p["rest"] = time.time() + 60

    def _wait(self):
        with self.lock:
            now = time.time()
            at = max(now, self.next_at, self.rest_until)
            self.next_at = at + 1.0 / max(0.1, self.rps * self.factor)
        if at > now:
            time.sleep(at - now)

    def _count(self, ok, t0, err="", blocked=False):
        with self.lock:
            s = self.stats
            if ok:
                s["ok"] += 1; s["ms"] += int((time.time() - t0) * 1000); s["last_ok"] = time.time(); self.factor = min(1.0, self.factor + 0.0005)
                if t0 > self.wave + 5:
                    self.blocks = 0
            else:
                s["errors"] += 1; s["last_error"] = err
                if blocked:
                    s["blocked"] += 1
                    if time.time() - self.wave < 2:           # many workers are refused at the same moment: that is one refusal, not two hundred
                        return
                    self.wave, self.factor = time.time(), max(0.02, self.factor / 2)
                    self.blocks += 1
                    if self.blocks >= 4:                      # still refused after slowing down: stop knocking for a while (30 s, 60 s ... 5 min)
                        rest = min(300, 30 * (self.blocks - 3))
                        self.rest_until = max(self.rest_until, time.time() + rest)

    def call(self, method, url, body=None, headers=None, sdk="1.9.5-5", tries=2):
        """-> parsed JSON, or None when the shop says 404."""
        text = compact(body) if body is not None else ""
        base = RD if "reliancedigital" in url else JM
        for n in range(tries):
            self._wait()
            h = {"Accept": "application/json, text/plain, */*", "Accept-Language": "en-US,en;q=0.9", "Origin": base, "Referer": base + "/",
                 "x-currency-code": "INR", **fp_headers(method, url, text, sdk), **(headers or {})}
            if text:
                h["Content-Type"] = "application/json"
            t0, px = time.time(), self._pick()
            s = getattr(self.local, "s", None)
            if s is None or self.local.p is not px:
                s = self.local.s = cffi.Session(impersonate="chrome")
                self.local.p = px
            try:
                r = s.request(method, url, data=text or None, headers=h, timeout=self.timeout, proxies={"http": px["url"], "https": px["url"]} if px else None)
            except Exception as e:
                self.local.s = None
                err = f"network: {type(e).__name__}"
                self._proxy_result(px, "wrong user name or password" if "407" in str(e) else type(e).__name__)
                self._count(False, t0, err)
                if n + 1 < tries:
                    continue
                raise ShopError(err)
            self._proxy_result(px, f"HTTP {r.status_code}" if r.status_code in (403, 407, 429) else "")
            if r.status_code == 404:
                self._count(True, t0)
                return None
            if r.status_code == 200:
                try:
                    d = r.json()
                    self._count(True, t0)
                    return d
                except ValueError:
                    err = "the answer was not JSON"
            else:
                err = f"HTTP {r.status_code}"
            self._count(False, t0, err, r.status_code in (403, 429))
            if r.status_code in (403, 429):
                self.local.s = None                           # a new connection = a new IP on a rotating proxy
            if r.status_code < 500 and r.status_code not in (200, 403, 429):
                break
        raise ShopError(err)


def row(ok=False, **k):
    return dict({"available": bool(ok), "price": None, "mrp": None, "qty": None, "delivery": None, "store": None, "store_name": None}, **k)


class Reliance:
    def __init__(self, client):
        self.c = client

    def _auth(self):
        return {"Authorization": "Bearer " + (os.getenv("RELIANCE_BEARER") or RD_BEARER)}

    def info(self, slug):
        """title, image, article id, price, mrp and the site's own Buy switch. None = no such product."""
        d = self.c.call("GET", f"{RD}/api/service/application/catalog/v1.0/products/{slug}/sizes/", headers=self._auth())
        if d is None:
            return None
        ids, pr = find(d, "seller_identifiers"), d.get("price") or {}
        out = {"article": str(ids[0]) if ids else None, "price": low(pr.get("effective")) or None, "mrp": low(pr.get("marked")) or None,
               "title": None, "image": None, "buy": d.get("sellable") is not False}
        try:
            c = self.c.call("GET", f"{RD}/ext/raven-api/catalog/v1.0/products/{slug}") or {}
            seo = re.sub(r"^Buy\s+|\s+at Reliance Digital\s*$", "", str((c.get("seo") or {}).get("title") or ""), flags=re.I)
            out["title"] = next((t for t in (c.get("name"), seo) if t and "<" not in t), None)
            out["image"] = next((m.get("url") for m in c.get("medias") or [] if m.get("type") == "image" and m.get("url")), None)
            if (c.get("_custom_json") or {}).get("transactable") is False:
                out["buy"] = False
        except ShopError:
            pass                                              # name and picture can wait; the price above is what matters
        return out

    def stock(self, article, pin):
        """Delivery to one pincode. Same rule as the working tracker: units AND (a real shipment, or home delivery with a date)."""
        d = self.c.call("POST", f"{RD}/ext/raven-api/inventory/multi/articles-v2",
                        {"articles": [{"article_id": str(article), "quantity": 0, "custom_json": {}}], "phone_number": "0", "pincode": str(pin), "request_page": "pdp"})
        root = (d or {}).get("data") if isinstance(d, dict) else None
        if not isinstance(root, dict):
            raise ShopError("the stock answer had no data")
        a = next((x for x in root.get("articles") or [] if isinstance(x, dict)), None)
        if not a:
            return row()
        qty = num(a.get("quantity")) or num(a.get("processed_quantity")) or 0
        cj = a.get("custom_json") if isinstance(a.get("custom_json"), dict) else {}
        when, ship, store = a.get("display_message") or a.get("secondary_display_message"), False, None
        for s in root.get("shipments") or []:
            has = any(str(x.get("article_id")) == str(a.get("article_id")) and (x.get("quantity") or 0) > 0 for x in s.get("articles") or [] if isinstance(x, dict))
            if has and s.get("fulfillment_meta"):
                ship, store = True, s["fulfillment_meta"].get("fulfillment_id")
                when = s.get("display_message") or s.get("secondary_display_message") or when
                break
        no = a.get("region_err") or qty <= 0 or cj.get("transactable", a.get("transactable")) is False
        return row(not no and (ship or (a.get("is_hd") and when)), qty=qty or None, delivery=when, store=store)

    def listing(self, url, page):
        """One page of a collection / category / search link -> ([items], next page or None, how many products in all)."""
        u, n = urlsplit(url), int(page or 1)
        q = {"page_id": "*", "page_no": n, "page_size": 12, "page_type": "number"}
        if u.path.startswith("/collection/"):
            path = f"/ext/raven-api/catalog/v1.0/collections/{u.path.split('/')[2]}/items"
        else:
            q["page_size"] = 20
            path, qs = "/ext/raven-api/catalog/v1.0/products", {k: v[0] for k, v in parse_qs(u.query).items() if not k.startswith(("page_", "internal_", "utm_"))}
            if qs.get("q"):
                q["q"] = qs.pop("q")
            sort = qs.pop("sort_on", None)
            if sort:
                q["sort_on"] = sort
            if qs:
                q["f"] = ":::".join(f"{k}:{v}" for k, v in qs.items())
        return listing_rows(self.c.call("GET", f"{RD}{path}?{urlencode(q)}", headers=self._auth()), RD, n + 1)

    def categories(self):
        """Every category of the site: [{group, name, count, url}]. The site sends the full list along with any category page."""
        d = self.c.call("GET", f"{RD}/ext/raven-api/catalog/v1.0/products?{urlencode({'filters': 'true', 'page_id': '*', 'page_no': 1, 'page_size': 12, 'page_type': 'number', 'f': 'category:smart-phones'})}", headers=self._auth())
        f = next((x for x in (d or {}).get("filters") or [] if (x.get("key") or {}).get("name") == "category"), None)
        if not f:
            raise ShopError("the category list was not in the answer")
        return [{"group": "Electronics", "name": v.get("display") or v["value"], "count": v.get("count"), "url": f"{RD}/products?category={v['value']}"} for v in f["values"] if v.get("value")]


class JioMart:
    def __init__(self, client, places=None, save_place=None):
        self.c, self.places, self.save_place = client, places if places is not None else {}, save_place or (lambda p: None)
        self.quick, self.lock, self.gates = {}, threading.Lock(), {}

    def _head(self, place=None, polygons=None):
        h = {"Authorization": "Bearer " + (os.getenv("JIOMART_BEARER") or JM_BEARER)}
        if place:
            h["x-location-detail"] = compact({"country": "INDIA", "country_iso_code": "IN", "city": place["city"], "pincode": place["pin"], "state": place["state"]})
            pos = {"latitude": str(place["lat"]), "longitude": str(place["lon"])}
            if polygons is not None:
                pos["polygon_ids"] = polygons
            h["x-geolocation"] = compact(pos)
        return h

    def _api(self, method, path, body=None, **k):
        return self.c.call(method, f"{JM}/api/service/application{path}", body, self._head(**k), sdk="1.10.3-89")

    def place(self, pin):
        """City, state and map position of a pincode; asked once, then kept in the database. None = JioMart does not know it.
        Our own position (locations.json) wins: JioMart's is wrong for some pincodes (110025 is placed 19 km away)."""
        pin = str(pin)
        if pin in self.places:
            return self.places[pin]
        d = self._api("GET", f"/logistics/v1.0/pincode/{pin}")
        r = next((x for x in (d or {}).get("data") or [] if isinstance(x, dict)), None)
        xy, own = ((r or {}).get("lat_long") or {}).get("coordinates") or [], LOCATIONS.get(pin) or [None] * 5
        lat, lon = (own[3], own[4]) if own[3] else (xy[1], xy[0]) if len(xy) == 2 else (None, None)
        if not r or lat is None:
            return None
        up = {p.get("sub_type"): p.get("name") for p in r.get("parents") or [] if isinstance(p, dict)}
        out = {"pin": pin, "city": up.get("city") or own[1] or "", "state": up.get("state") or "", "lat": lat, "lon": lon}
        self.places[pin] = out
        self.save_place(out)
        return out

    def stores(self, place, keep=1800):
        """The Quick stores that deliver to this place (kept for half an hour)."""
        with self.lock:
            gate = self.gates.setdefault(place["pin"], threading.Lock())
        with gate:                                            # many workers need the same pincode: only the first one asks
            m = self.quick.get(place["pin"])
            return m[1] if m and time.time() - m[0] < keep else self._stores(place)

    def _stores(self, place):
        d = self._api("GET", "/logistics/v1.0/delivery-promise", place=place)
        out = []
        for s in (d or {}).get("items") or []:
            a, t = s.get("address") or {}, s.get("timings") or {}
            for j in s.get("journey_wise_promise") or []:
                poly = (j.get("meta") or {}).get("polygon_id")
                if j.get("journey") == "quickcommerce" and poly and s.get("is_accepting_order") is not False:
                    hhmm = lambda x: f"{(x or {}).get('hour', 0):02d}:{(x or {}).get('minute', 0):02d}"  # noqa: E731
                    out.append({"id": str(s.get("uid")), "code": s.get("code"), "name": s.get("display_name"), "dept": s.get("department_name"), "polygon": poly,
                                "city": a.get("city"), "pin": str(a.get("pincode") or ""), "lat": a.get("latitude"), "lon": a.get("longitude"),
                                "open": hhmm(t.get("opening")), "close": hhmm(t.get("closing")), "eta": (j.get("delivery_promise") or {}).get("message")})
        with self.lock:
            self.quick[place["pin"]] = (time.time(), out)
        return out

    def info(self, slug):
        """Name, picture and size of a product. None = no such product."""
        d = self._api("GET", f"/catalog/v2.0/products/{slug}/sizes")
        if d is None:
            return None
        sizes = [s for s in d.get("sizes") or [] if s.get("value")]
        size = next((s["value"] for s in sizes if s.get("is_available")), sizes[0]["value"] if sizes else "OS")
        out = {"title": d.get("product_name"), "image": None, "size": size, "buy": d.get("sellable") is not False}
        try:
            c = self._api("GET", f"/catalog/v1.0/products/{slug}/detail") or {}
            out["title"] = out["title"] or c.get("name")
            out["image"] = next((m.get("url") for m in c.get("medias") or [] if m.get("type") == "image" and m.get("url")), None)
        except ShopError:
            pass
        return out

    def prices(self, items, pin, quick):
        """[(slug, size)] at one pincode -> {slug: row}. quick=True counts only answers from a Quick store.
        None = this pincode has no Quick store (or JioMart does not know the pincode)."""
        place = self.place(pin)
        if not place:
            return None
        polygons = [s["polygon"] for s in self.stores(place)] if quick else []
        if quick and not polygons:
            return None
        d = self._api("POST", "/catalog/v1.0/products/sizes/price", {"items": [{"slug": s, "size": z} for s, z in items]}, place=place, polygons=polygons)
        if d is None and len(items) > 1:                      # one dead product must not hide the others
            out = {}
            for it in items:
                out.update(self.prices([it], pin, quick) or {})
            return out
        if d is not None and not isinstance(d.get("items"), list):
            raise ShopError("the price answer had no items")
        out = {s: row() for s, _ in items}
        for x in (d or {}).get("items") or []:
            if x.get("slug") not in out:
                continue
            ways = [j for j in x.get("journey_wise_promise") or [] if isinstance(j, dict)]
            way = next((j for j in ways if j.get("journey") == "quickcommerce"), None) if quick else (ways[0] if ways else {})
            if way is None:
                continue                                      # it would come from the courier warehouse: not a Quick answer
            pr, st, qty = x.get("price") or {}, x.get("store") or {}, num(x.get("quantity")) or 0
            out[x["slug"]] = row(qty > 0 and x.get("is_serviceable") is not False, price=num(pr.get("effective")) or None, mrp=num(pr.get("marked")) or None, qty=qty or None,
                                 delivery=(way.get("delivery_promise") or x.get("delivery_promise") or {}).get("message"), store=str(st.get("uid") or "") or None, store_name=st.get("name"), by_quick=way.get("journey") == "quickcommerce")
        return out

    def listing(self, url, page):
        u = urlsplit(url)
        if u.path.startswith("/collection/"):
            n = int(page or 1)
            path, q, nxt = f"/collections/{u.path.split('/')[2]}/items", {"filters": "false", "page_id": n, "page_no": n, "page_size": 12, "page_type": "number"}, n + 1
        else:
            qs = {k: v[0] for k, v in parse_qs(u.query).items() if k != "journey" and not k.startswith(("page_", "utm_"))}
            path, q, nxt = "/products", {"page_id": page or "*", "page_size": 50, "sort_on": qs.pop("sort_on", "popular")}, None
            if qs.get("q"):
                q["q"] = qs.pop("q")
            return self._forms([f"{k}:{v}" for k, v in qs.items()], lambda f, h: self._list(path, dict(q, f=f), h, nxt), lambda r: r[0] or page)
        return self._list(path, q, self._head(), nxt)

    def _list(self, path, q, head, nxt):
        return listing_rows(self.c.call("GET", f"{JM}/ext/vertex/application/api/v1.0{path}?{urlencode({k: v for k, v in q.items() if v != ''})}", headers=head, sdk="1.10.3-89"), JM, nxt)

    form = None                                               # which of the three forms below JioMart answers; found once, then kept

    def _forms(self, filters, ask, good):
        """JioMart wants to be told the kind of delivery with a category. Tries: courier, nothing, the Quick stores of one Delhi area."""
        err, last = None, None
        for form in ([self.form] if self.form else ["courier", "plain", "quick"]):
            f, head = list(filters), self._head()
            if form == "courier":
                f += ["journey:standard", "store_ids:"]
            elif form == "quick":
                place = self.place("110025")
                st = self.stores(place) if place else []
                f += ["journey:quickcommerce", "store_ids:" + "||".join(f"{s['id']}#{(s['dept'] or '').upper()}" for s in st)]
                head = self._head(place, [s["polygon"] for s in st])
            try:
                last = ask(":::".join(f), head)
            except ShopError as e:
                err = e
                continue
            if good(last):
                self.form = form
                return last
        if last is None:
            raise err or ShopError("no answer")
        return last

    def categories(self):
        """[{group, name, count, url}], from the site's own filter list (department > category)."""
        def ask(f, head):
            d = self.c.call("GET", f"{JM}/ext/vertex/application/api/v1.0/filters?{urlencode({'f': re.sub(r'#[A-Z]*', '', f)} if f else {})}", headers=head, sdk="1.10.3-89")
            return {x["key"]["name"]: x["values"] for x in (d or {}).get("filters") or [] if x.get("key")}
        keep, self.form = self.form, None                     # the filter call and the product call may accept different forms
        try:
            d = self._forms([], ask, lambda r: r.get("l1_category"))
        finally:
            self.form = keep
        dep = {v.get("uid"): v for v in d.get("department") or []}
        l1 = {v.get("uid"): v for v in d.get("l1_category") or []}
        out = []
        for level, rows in (("l1_category", d.get("l1_category") or []), ("l2_category", d.get("l2_category") or [])):
            for v in rows:
                h = (v.get("hierarchy") or [{}])[0]
                up, one = dep.get(h.get("department")), l1.get(h.get("l1"))
                q = {}
                if up:
                    q["department"] = up["value"]
                if level == "l2_category" and one:
                    q["l1_category"] = one["value"]
                q[level] = v["value"]
                out.append({"group": (one or {}).get("display") or "Other" if level == "l2_category" else "Whole departments", "name": v.get("display") or v["value"], "count": v.get("count"), "url": f"{JM}/products?{urlencode(q)}"})
        if not out:
            raise ShopError("the category list was empty")
        return out


def listing_rows(d, base, nxt):
    if d is None:
        return [], None, 0
    if not isinstance(d.get("items"), list):
        raise ShopError("the list answer had no items")
    out = []
    for x in d["items"]:
        pr = x.get("price") or {}
        price = low(pr.get("effective"))
        if x.get("slug") and price:
            out.append({"slug": x["slug"], "title": x.get("name") or x["slug"], "price": price, "mrp": low(pr.get("marked")) or None, "ok": x.get("sellable") is not False and (x.get("_custom_json") or {}).get("transactable") is not False, "code": str(x.get("item_code") or ""),
                        "url": f"{base}/product/{x['slug']}", "image": next((m.get("url") for m in x.get("medias") or [] if m.get("url")), None)})
    pg = d.get("page") or {}
    return out, ((nxt or pg.get("next_id")) if pg.get("has_next") and d["items"] else None), num(pg.get("item_total")) or 0
