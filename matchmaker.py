#!/usr/bin/env python3
"""Protokol Metan-X oda servisi: 6 haneli kodla oda kurma ve katılma. Yalnızca standart kütüphane kullanır.

    python server/matchmaker.py --godot /yol/godot [--public-host oyun.ornek.com] [--ports 7900-7949]

Her oda, bu makinede çalışan ayrı bir oyuncusuz Godot sürecidir (bkz. scripts/core/room_process.gd). Oyuncular odaya
doğrudan UDP ile bağlanır; servis yalnızca kodu adrese çevirir ve süreçleri yönetir.

    GET  /health                                    -> { ok, protocol, rooms }
    POST /rooms        { protocol }                 -> 201 { code, host, port, key }
    POST /rooms/join   { protocol, code }           -> 200 { code, host, port, key }

Hata: { error, retry_after? }. 404 not_found, 409 full | in_game, 426 version, 429 rate_limited, 503 busy.
`host` null ise istemci, servise ulaştığı adresi kullanır.
"""

import argparse
import collections
import http.server
import ipaddress
import json
import os
import pathlib
import re
import secrets
import signal
import socket
import subprocess
import sys
import threading
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
MAX_PLAYERS = 8
MAX_BODY = 1024
MAX_REQUESTS_AT_ONCE = 64
START_TIMEOUT = 25.0
START_ATTEMPTS = 3
# Oda süreci her 10 sn'de bir satır yazar (RoomProcess.HEARTBEAT). Bu kadar susan süreç donmuştur.
SILENCE_LIMIT = 60.0
SWEEP_INTERVAL = 1.0
# Kapanan odanın portu hemen verilmez: eski istemcilerin geç kalan paketleri yeni odaya düşmesin.
PORT_COOLDOWN = 10.0
STATE_PREFIX = "@room "


def log(text):
    print(time.strftime("[%Y-%m-%d %H:%M:%S] ") + text, flush=True)


class Limiter:
    """Kayan pencere: `window` saniyede adres başına en çok `limit` olay."""

    def __init__(self, limit, window):
        self.limit, self.window = limit, window
        self._hits = {}
        self._lock = threading.Lock()

    def hit(self, key, now=None):
        now = time.monotonic() if now is None else now
        with self._lock:
            self._hits.setdefault(key, collections.deque(maxlen=self.limit)).append(now)
            if len(self._hits) > 10000:
                self._hits = {k: v for k, v in self._hits.items() if v[-1] > now - self.window}

    def wait(self, key, now=None):
        """Sınır dolduysa kaç saniye bekleneceği, dolmadıysa 0."""
        now = time.monotonic() if now is None else now
        with self._lock:
            hits = self._hits.get(key)
            if not hits or len(hits) < self.limit:
                return 0
            return max(0, int(hits[0] + self.window - now + 0.999))


class Refused(Exception):
    def __init__(self, status, error, retry_after=None):
        super().__init__(error)
        self.status, self.error, self.retry_after = status, error, retry_after


class Room:
    """Bir oda süreci. Durumunu, sürecin standart çıktısına yazdığı `@room {...}` satırlarından öğrenir."""

    def __init__(self, port, owner, command):
        self.port, self.owner = port, owner
        self.code = None
        # Kodu tahmin etmeyip porta doğrudan bağlanan biri anahtarı bilmez, odaya alınmaz.
        self.key = secrets.token_hex(16)
        self.state, self.players = "starting", 0
        self.created = self.last_seen = time.monotonic()
        self.settled = threading.Event()  # hazır oldu ya da kapandı
        # Anahtar komut satırına yazılmaz: süreç listesinde herkese görünürdü.
        self.process = subprocess.Popen(
            command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL, text=True, encoding="utf-8",
            errors="replace", env={**os.environ, "METANX_ROOM_KEY": self.key}, start_new_session=os.name != "nt")
        threading.Thread(target=self._read, daemon=True).start()

    def _read(self):
        with self.process.stdout as output:
            for line in output:
                line = line.rstrip()
                if line.startswith(STATE_PREFIX):
                    try:
                        data = json.loads(line[len(STATE_PREFIX):])
                        self.state, self.players = str(data["state"]), int(data["players"])
                    except (ValueError, KeyError, TypeError):
                        continue
                    self.last_seen = time.monotonic()
                    self.settled.set()
                elif line:
                    log(f"  oda :{self.port} | {line}")
        self.process.wait()
        self.settled.set()

    def is_running(self):
        return self.process.poll() is None

    def stop(self):
        if not self.is_running():
            return
        if os.name == "nt":
            # Godot'nun konsol exe'si asıl süreci çocuk olarak açar; ikisi birden kapanmalı.
            subprocess.run(["taskkill", "/T", "/F", "/PID", str(self.process.pid)], capture_output=True)
        else:
            os.killpg(self.process.pid, signal.SIGKILL)
        try:
            self.process.wait(5)
        except subprocess.TimeoutExpired:
            log(f"oda :{self.port} kapatılamadı (süreç {self.process.pid})")


class Matchmaker:
    def __init__(self, room_command, protocol, ports, public_host=None, max_age=6 * 3600.0, rooms_per_address=3,
                 failed_joins=(8, 600.0), creations=(6, 600.0)):
        """`room_command(port)`: oda sürecinin komutu."""
        self.room_command, self.protocol, self.ports = room_command, protocol, list(ports)
        self.public_host, self.max_age, self.rooms_per_address = public_host, max_age, rooms_per_address
        self.failed_joins, self.creations = Limiter(*failed_joins), Limiter(*creations)
        self.rooms = {}         # kod -> Room
        self._starting = set()  # henüz kodu olmayan odalar
        self._resting = {}      # port -> yeniden verilebileceği an
        self._lock = threading.RLock()
        self._closed = threading.Event()
        threading.Thread(target=self._sweep_forever, daemon=True).start()

    # --- İstekler ---

    def create(self, address, protocol):
        self._check_version(protocol)
        self._check_limit(self.creations, address)
        self.creations.hit(address)
        for _ in range(START_ATTEMPTS):
            room = self._start_room(address)
            room.settled.wait(START_TIMEOUT)
            with self._lock:
                self._starting.discard(room)
                if room.is_running() and room.state != "starting" and not self._closed.is_set():
                    room.code = self._new_code()
                    self.rooms[room.code] = room
                    log(f"oda :{room.port} açıldı ({len(self.rooms)} oda)")
                    return self._describe(room)
                self._resting[room.port] = time.monotonic() + PORT_COOLDOWN
            room.stop()
            log(f"oda :{room.port} açılamadı, başka port deneniyor")
        raise Refused(503, "busy")

    def join(self, address, protocol, code):
        self._check_version(protocol)
        # Başarılı katılım sayacı sıfırlamaz: yoksa saldırgan araya kendi odasını sokup sınırı aşardı.
        self._check_limit(self.failed_joins, address)
        with self._lock:
            room = self.rooms.get(code) if isinstance(code, str) else None
            if room is None or not room.is_running():
                self.failed_joins.hit(address)
                raise Refused(404, "not_found")
            if room.state == "game":
                raise Refused(409, "in_game")
            if room.players >= MAX_PLAYERS:
                raise Refused(409, "full")
            return self._describe(room)

    def _check_version(self, protocol):
        if protocol != self.protocol:
            raise Refused(426, "version")

    @staticmethod
    def _check_limit(limiter, address):
        wait = limiter.wait(address)
        if wait:
            raise Refused(429, "rate_limited", wait)

    def _describe(self, room):
        return {"code": room.code, "host": self.public_host, "port": room.port, "key": room.key}

    # --- Süreçler ---

    def _start_room(self, address):
        with self._lock:
            active = list(self.rooms.values()) + list(self._starting)
            if self._closed.is_set() or sum(room.owner == address for room in active) >= self.rooms_per_address:
                raise Refused(503 if self._closed.is_set() else 429, "busy" if self._closed.is_set() else "rate_limited", 60)
            now = time.monotonic()
            used = {room.port for room in active}
            port = next((p for p in self.ports if p not in used and self._resting.get(p, 0) <= now and is_port_free(p)), None)
            if port is None:
                raise Refused(503, "busy")
            room = Room(port, address, self.room_command(port))
            self._starting.add(room)
            return room

    def _new_code(self):
        while True:
            code = f"{secrets.randbelow(10 ** 6):06d}"
            if code not in self.rooms:
                return code

    def _sweep_forever(self):
        while not self._closed.wait(SWEEP_INTERVAL):
            self.sweep()

    def sweep(self):
        """Kapanmış odaları siler; donmuş ya da çok yaşlı olanları kapatır. Boş oda kendiliğinden kapanır (RoomProcess)."""
        now = time.monotonic()
        doomed = []
        with self._lock:
            for code, room in list(self.rooms.items()):
                reason = None
                if not room.is_running():
                    reason = f"kapandı (çıkış {room.process.returncode})"
                elif now - room.last_seen > SILENCE_LIMIT:
                    reason = "yanıt vermiyor, kapatılıyor"
                elif now - room.created > self.max_age:
                    reason = "süresi doldu, kapatılıyor"
                if reason:
                    del self.rooms[code]
                    self._resting[room.port] = now + PORT_COOLDOWN
                    doomed.append(room)
                    log(f"oda :{room.port} {reason} ({len(self.rooms)} oda)")
        for room in doomed:
            room.stop()

    def close(self):
        self._closed.set()
        with self._lock:
            rooms = list(self.rooms.values()) + list(self._starting)
            self.rooms.clear()
        for room in rooms:
            room.stop()


def is_port_free(port):
    with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as probe:
        try:
            probe.bind(("", port))
            return True
        except OSError:
            return False


def address_key(address):
    """Sınırların anahtarı. IPv6'da tek kişi /64'ün tamamına sahiptir."""
    try:
        ip = ipaddress.ip_address(address)
    except ValueError:
        return address
    if ip.version == 6 and ip.ipv4_mapped:
        return str(ip.ipv4_mapped)
    return str(ipaddress.ip_network((ip, 64), strict=False)) if ip.version == 6 else str(ip)


class Handler(http.server.BaseHTTPRequestHandler):
    timeout = 10  # yarım bırakılan istek iş parçacığını tutmasın
    server_version, sys_version = "metanx", ""

    def do_GET(self):
        if self.path == "/health":
            matchmaker = self.server.matchmaker
            self._send(200, {"ok": True, "protocol": matchmaker.protocol, "rooms": len(matchmaker.rooms)})
        else:
            self._send(404, {"error": "unknown_path"})

    def do_POST(self):
        matchmaker = self.server.matchmaker
        try:
            body = self._read_body()
            if self.path == "/rooms":
                self._send(201, matchmaker.create(self._address(), body.get("protocol")))
            elif self.path == "/rooms/join":
                self._send(200, matchmaker.join(self._address(), body.get("protocol"), body.get("code")))
            else:
                raise Refused(404, "unknown_path")
        except Refused as refused:
            answer = {"error": refused.error}
            if refused.retry_after:
                answer["retry_after"] = refused.retry_after
            self._send(refused.status, answer)

    def _read_body(self):
        length = self.headers.get("Content-Length", "")
        if not length.isdigit() or int(length) > MAX_BODY:
            raise Refused(413 if length.isdigit() else 411, "bad_request")
        try:
            body = json.loads(self.rfile.read(int(length)))
        except ValueError:
            body = None
        if not isinstance(body, dict):
            raise Refused(400, "bad_request")
        return body

    def _address(self):
        address = self.client_address[0]
        if self.server.behind_proxy:
            # Son değeri kendi vekilimiz yazar; öncekileri istemci uydurabilir.
            address = self.headers.get("X-Forwarded-For", address).split(",")[-1].strip()
        return address_key(address)

    def _send(self, status, data):
        payload = json.dumps(data).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(payload)

    def log_message(self, *_args):
        pass  # adresleri ve kodları günlüğe yazmayız


class Server(http.server.ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self, address, matchmaker, behind_proxy=False):
        self.matchmaker, self.behind_proxy = matchmaker, behind_proxy
        self._slots = threading.BoundedSemaphore(MAX_REQUESTS_AT_ONCE)
        super().__init__(address, Handler)

    def process_request(self, request, client_address):
        if not self._slots.acquire(blocking=False):
            self.shutdown_request(request)
            return
        super().process_request(request, client_address)

    def process_request_thread(self, request, client_address):
        try:
            super().process_request_thread(request, client_address)
        finally:
            self._slots.release()

    def handle_error(self, _request, _client_address):
        error = sys.exc_info()[1]
        if not isinstance(error, (ConnectionError, TimeoutError)):
            log(f"istek hatası: {error!r}")


def read_protocol(project):
    source = (project / "scripts/core/network_manager.gd").read_text(encoding="utf-8")
    return int(re.search(r"^const PROTOCOL_VERSION := (\d+)", source, re.M).group(1))


def find_godot():
    """GODOT değişkeni ya da (yalnızca bu bilgisayardaki gibi) yandaki projelerin tools/godot klasörü."""
    if os.environ.get("GODOT"):
        return os.environ["GODOT"]
    found = [path for folder in (ROOT, ROOT.parent) for pattern in ("tools/godot/Godot_v4*_console.exe", "*/tools/godot/Godot_v4*_console.exe")
             for path in sorted(folder.glob(pattern))]
    return str(found[0]) if found else "godot"


def parse_ports(text):
    first, _, last = text.partition("-")
    ports = range(int(first), int(last or first) + 1)
    if not ports or ports[0] < 1024 or ports[-1] > 65535:
        raise argparse.ArgumentTypeError("1024-65535 arasında bir aralık yaz: 7900-7949")
    return ports


def main():
    parser = argparse.ArgumentParser(description="Protokol Metan-X oda servisi")
    parser.add_argument("--bind", default="127.0.0.1", help="HTTP adresi (varsayılan yalnızca bu bilgisayar; LAN için 0.0.0.0)")
    parser.add_argument("--http-port", type=int, default=8770)
    parser.add_argument("--public-host", help="oyuncuların odalara bağlanacağı ad ya da IP; verilmezse servisin adresi")
    parser.add_argument("--ports", type=parse_ports, default=parse_ports("7900-7949"), help="odaların UDP portları; oda sayısının üst sınırı da budur")
    parser.add_argument("--godot", default=find_godot(), help="Godot ya da --exported ile dışa aktarılmış sunucu")
    parser.add_argument("--project", type=pathlib.Path, default=ROOT)
    parser.add_argument("--exported", action="store_true", help="--godot dışa aktarılmış oyundur; --protocol de gerekir")
    parser.add_argument("--protocol", type=int, help="varsayılan: NetworkManager.PROTOCOL_VERSION")
    parser.add_argument("--empty-timeout", type=float, default=60.0, help="boş oda kaç saniye sonra kapanır")
    parser.add_argument("--rooms-per-address", type=int, default=3, help="bir IP'nin aynı anda açık tutabileceği oda; mobil ağlarda çok kişi aynı IP'yi paylaşır")
    parser.add_argument("--behind-proxy", action="store_true", help="istemci adresini X-Forwarded-For'dan al (yalnızca kendi vekilinin arkasında)")
    options = parser.parse_args()
    if options.exported and options.protocol is None:
        parser.error("--exported ile --protocol de verilmeli")
    protocol = options.protocol if options.protocol is not None else read_protocol(options.project)

    def room_command(port):
        path = [] if options.exported else ["--path", str(options.project)]
        return [options.godot, "--headless", *path, "--", "--server", f"--port={port}", f"--empty-timeout={options.empty_timeout:g}"]

    matchmaker = Matchmaker(room_command, protocol, options.ports, options.public_host, rooms_per_address=options.rooms_per_address)
    server = Server((options.bind, options.http_port), matchmaker, options.behind_proxy)
    signal.signal(signal.SIGTERM, lambda *_: threading.Thread(target=server.shutdown).start())
    log(f"Oda servisi hazır: http://{options.bind}:{server.server_port}  (sürüm {protocol}, en çok {len(options.ports)} oda, UDP {options.ports[0]}-{options.ports[-1]})")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        log("Kapanıyor, odalar kapatılıyor")
        matchmaker.close()
        server.server_close()


if __name__ == "__main__":
    main()
