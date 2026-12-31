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
    if parts[:1] == ["search"] and parse_qs(u.query).get("q"):
        return {"shop": shop, "kind": "list", "slug": "", "url": f"{base}/products?{urlencode({'q': parse_qs(u.query)['q'][0]})}"}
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


def offer(kind, code, text, price):
    """One offer in one shape. amount = what it takes off this product's price, worked out from the text ("10% up to Rs 10000", "Flat Rs 3000"); None when the text has no clear number."""
    t = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", str(text))).strip()
    n = lambda s: float(s.replace(",", ""))  # noqa: E731
    money = r"(?:rs\.?|₹|inr)\s*([\d,]*\d)"
    pct, cap = re.search(r"(\d+(?:\.\d+)?)\s*%", t), re.search(r"(?:up ?to|max(?:imum)?(?: discount)?(?: up ?to)?)\s*(?:rs\.?|₹|inr)?\s*([\d,]*\d)", t, re.I)
    flat, least = re.search(r"(?:flat|get|extra|instant discount of)\s*" + money, t, re.I), re.search(r"(?:min(?:imum)?[^\d₹%]{0,28}|orders? (?:above|of) )(?:rs\.?|₹)?\s*([\d,]*\d)", t, re.I)
    amount = None
    if pct and price:
        amount = price * float(pct.group(1)) / 100
        amount = min(amount, n(cap.group(1))) if cap else amount
    elif flat:
        amount = n(flat.group(1))
    if amount and least and price and price < n(least.group(1)):
        amount = None                                         # the price is below the minimum order
    return {"kind": kind, "code": str(code or ""), "text": t[:200], "amount": int(amount) if amount else None}


def emi_offers(cards):
    """{bank card: [plans]} -> one No Cost EMI offer per card: its longest one. blocked = the amount blocked on the card."""
    out = []
    for card, plans in cards.items():
        p = max((x for x in plans if x.get("emi_type") == "NO_COST_EMI" and (x.get("tenure") or 0) > 0), key=lambda x: x["tenure"], default=None)
        if p:
            off, back = p.get("offer_amount") or 0, p.get("interest_discount") or 0
            name = re.sub(r"\bCard Card\b", "Card", card.title().replace("Hdfc", "HDFC").replace("Sbi", "SBI").replace("Icici", "ICICI").replace("Idfc", "IDFC").replace("Rbl", "RBL").replace("Hsbc", "HSBC").replace(" Bank Credit Card", " Credit Card").replace(" Bank Debit Card", " Debit Card"))
            out.append({"kind": "emi", "code": "EMI " + card, "text": f"{name}: No Cost EMI {p['tenure']} months" + (f" + ₹{int(off):,} off" if off else ""), "amount": int(off) or None, "months": p["tenure"],
                        "blocked": int((p.get("transaction_amount") or 0) - off - back)})
    return sorted(out, key=lambda o: o["blocked"])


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

    def offers(self, slug, code, price, cat=None, brand=None):
        """Bank offers, coupons and No Cost EMI of one product: one call."""
        d = ((self.c.call("GET", f"{RD}/ext/raven-api/promotions?" + urlencode({"article-id": code, "slug": slug})) or {}).get("data")) or {}
        out, seen = [], set()
        for o in (d.get("bank_offers") or []) + (d.get("top_bank_offers") or []):
            t = o.get("offer_desc")
            if t and o.get("offer_code") and t not in seen:
                seen.add(t)
                x = offer("bank", o["offer_code"], t, price)
                if price and price < (o.get("min_car_amount") or 0):
                    x["amount"] = None
                out.append(x)
        for o in d.get("product_offers") or []:
            t = o.get("offer_desc") or o.get("offer_text") or o.get("title") if isinstance(o, dict) else None
            if t:
                out.append(offer("checkout", o.get("offer_code") or t, t, price))
        best = num((d.get("article_coupon_promo") or {}).get("best_price_with_coupon_promo"))
        if best and price and best < price:
            out.append({"kind": "coupon", "code": "best price", "text": f"₹{int(best):,} with coupon at checkout", "amount": int(price - best)})
        return out + emi_offers(d.get("emi_data") or {})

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
        self.bank = (0, {})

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

    # Lists and categories answer only with a delivery place ("invalid pincode" without one). One fixed place is used, so a list is always the same list.
    HOME = {"pin": "110025", "city": "DELHI", "state": "DELHI", "lat": 28.56258, "lon": 77.28643}
    COURIER = ["journey:standard", "store_ids:"]

    def _vertex(self, path, q):
        return self.c.call("GET", f"{JM}/ext/vertex/application/api/v1.0{path}?{urlencode(q)}", headers=self._head(self.HOME, []), sdk="1.10.3-89")

    def listing(self, url, page):
        """12 products a page (JioMart never sends more). page_no AND page_id are needed: with page_id alone every page is page 1."""
        u, n = urlsplit(url), int(page or 1)
        q = {"page_id": n, "page_no": n, "page_size": 12, "page_type": "number"}
        if u.path.startswith("/collection/"):
            return listing_rows(self._vertex(f"/collections/{u.path.split('/')[2]}/items", dict(q, filters="false")), JM, n + 1)
        qs = {k: v[0] for k, v in parse_qs(u.query).items() if k != "journey" and not k.startswith(("page_", "utm_", "internal_"))}
        q["sort_on"] = qs.pop("sort_on", "popular")
        if qs.get("q"):
            q["q"] = qs.pop("q")
        q["f"] = ":::".join([f"{k}:{v}" for k, v in qs.items()] + self.COURIER)
        return listing_rows(self._vertex("/products", q), JM, n + 1)

    def categories(self):
        """[{group, name, count, url}] from the site's own filter list, down to the smallest categories (Smartphones is one of those)."""
        d = self._vertex("/filters", {"f": ":::".join(self.COURIER)})
        d = {x["key"]["name"]: x["values"] for x in (d or {}).get("filters") or [] if x.get("key")}
        up = {k: {v.get("uid"): v.get("display") for v in d.get(k) or []} for k in ("department", "l1_category", "l2_category")}
        out = []
        for level, parent, key in (("l3_category", "l2_category", "l2"), ("l2_category", "l1_category", "l1"), ("l1_category", "department", "department")):
            for v in d.get(level) or []:
                h = (v.get("hierarchy") or [{}])[0]
                group = up[parent].get(h.get(key)) or "Other"
                out.append({"group": group if level != "l1_category" else f"{group} (whole department)", "name": v.get("display") or v["value"], "count": v.get("count"), "url": f"{JM}/products?{urlencode({level: v['value']})}"})
        if not any("smartphones-l3" in c["url"] for c in out):
            out.insert(0, {"group": "Mobiles", "name": "Smartphones", "count": None, "url": f"{JM}/products?l3_category=smartphones-l3"})
        return out

    def offers(self, slug, code, price, cat, brand):
        """Bank offers, No Cost EMI, coupons and checkout discounts of one product."""
        now = time.time()
        with self.gates.setdefault("offers", threading.Lock()):       # one big list for the whole site, read every 10 minutes
            if now - self.bank[0] > 600:
                d = self.c.call("GET", f"{JM}/ext/emi/get-offers") or {}
                by = {}
                for o in d.get("offerList") or []:
                    for a in o.get("articleId") or []:
                        by.setdefault(str(a), []).append((o.get("offerCode"), o.get("offerDescription")))
                self.bank = (now, by)
        out = [offer("bank", c, t, price) for c, t in self.bank[1].get(str(code), []) if t]
        uid = re.search(r"-(\d+)$", slug)
        d = self._api("GET", f"/promotion/v1.0/available-promotions?page_size=50&slug={slug}", place=self.HOME, polygons=[]) or {}
        for p in d.get("available_promotions") or []:
            mine = any(uid and int(uid.group(1)) in (r.get("item_id") or []) for r in (p.get("buy_rules") or {}).values() if isinstance(r, dict))
            if mine and p.get("offer_text") and not re.match(r"shop (for|worth)", p["offer_text"], re.I):      # "Shop for 199 & get a kettle" is not an offer on this product
                o = offer("checkout", p.get("id"), p["offer_text"], price)
                amt = next((num((r.get("offer") or {}).get("discount_amount")) for r in p.get("discount_rules") or []), None)
                out.append(dict(o, amount=amt or o["amount"]))
        d = self._api("GET", f"/cart/v1.0/coupon?slug={slug}", place=self.HOME, polygons=[]) or {}
        out += [offer("coupon", c["coupon_code"], c.get("title") or c["coupon_code"], price) for c in d.get("available_coupon_list") or [] if c.get("coupon_code")]
        if cat and brand and price:
            d = self.c.call("GET", f"{JM}/ext/emi/get-plans?" + urlencode({"sku": code, "price": price, "cat_id": cat, "brand_id": brand, "vertical": "ELECTRONICS", "ph": 0, "is_3p": 0})) or {}
            plans = d.get("plans") if isinstance(d.get("plans"), dict) else {}
            out += emi_offers(plans.get("NO_COST_EMI") or {})
        return out


def groups(x):
    """Category and sub-category of a listed product, in words."""
    a, one = x.get("attributes") or {}, lambda v: v[0] if isinstance(v, list) and v else v if isinstance(v, str) else None  # noqa: E731
    last = ((x.get("categories") or [{}])[0] or {}).get("name")
    if a.get("l1-category"):
        return {"c1": one(a["l1-category"]), "c2": one(a.get("l3-category")) or one(a.get("l2-category")) or last}
    top = one(a.get("default_category_l2"))
    return {"c1": re.sub(r"\b(Tv|Ac|Led|Diy|Pc)s?\b", lambda m: m.group(0).upper().replace("S", "s") if m.group(0)[-1] == "s" else m.group(0).upper(), top.replace("-", " ").title()) if top else last, "c2": last}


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
                        "cat": ((x.get("categories") or [{}])[0] or {}).get("uid"), "brand": (x.get("brand") or {}).get("uid"),
                        "bname": (x.get("brand") or {}).get("name"), **groups(x), "url": f"{base}/product/{x['slug']}", "image": next((m.get("url") for m in x.get("medias") or [] if m.get("url")), None)})
    pg = d.get("page") or {}
    return out, ((nxt or pg.get("next_id")) if pg.get("has_next") and d["items"] else None), num(pg.get("item_total")) or 0
