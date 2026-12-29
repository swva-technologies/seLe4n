#!/usr/bin/env python3
# seLe4n  - A Lean Microkernel
# Copyright (C) 2026  Adam Hall
# This program comes with ABSOLUTELY NO WARRANTY.
# This is free software, and you are welcome to redistribute it
# under certain conditions. See: https://github.com/swva-technologies/seLe4n/blob/main/LICENSE
"""A stand-in board for `scripts/rpi5_bench.sh self-test` (WS-BP BP8.6).

Serves the part of a Shelly Gen2+ plug's RPC the bench calls
(`Switch.GetStatus`, `Switch.Set` with `on` and `toggle_after`) on a
loopback port, and plays a recorded serial log into a pseudo-terminal each
time the plug switches on, as the board prints on its UART once powered.

    rpi5_bench_fakes.py LOG [--password PW] [--on-command CMD] [--stale FILE]

Prints `PORT <n>` and `SERIAL <path>`, then serves until its standard input
closes.  With a password the plug answers 401 with a digest challenge until a
request carries an `Authorization: Digest` header naming user `admin`; the
fake checks the header's presence and user, not the digest arithmetic, which
is curl's.  Each request is appended to the journal on standard error as
`<method> <query>`, so a self-test can hold the bench to the calls it made.

With `--on-command` the board is a program instead of a recording: each
switch-on runs CMD under `sh -c` with its standard output streamed into the
pseudo-terminal, and each switch-off ends it -- an emulated board, such as
rpi5_machine's `raspi5b` booting the files the bench staged.

With `--stale` FILE is written into the pseudo-terminal before the plug
answers anything: output a previous powered-on session left queued on the
line, which no run may count as its own.
"""

import http.server
import json
import os
import pty
import signal
import subprocess
import sys
import threading
import urllib.parse


def main(argv):
    options = {}
    rest = argv[2:]
    while rest and len(rest) >= 2 and rest[0] in ("--password", "--on-command", "--stale"):
        options[rest[0]] = rest[1]
        rest = rest[2:]
    if len(argv) < 2 or rest:
        print(__doc__.strip().split("\n\n")[1], file=sys.stderr)
        return 2
    with open(argv[1], encoding="utf-8") as handle:
        log_lines = handle.read().splitlines()
    password = options.get("--password")
    command = options.get("--on-command")
    running = {}
    master, slave = pty.openpty()
    slave_path = os.ttyname(slave)
    if "--stale" in options:
        with open(options["--stale"], encoding="utf-8") as handle:
            for line in handle.read().splitlines():
                os.write(master, (line + "\r\n").encode())
    state = {"output": True}
    lock = threading.Lock()

    def play():
        if command is None:
            for line in log_lines:
                os.write(master, (line + "\r\n").encode())
            return
        child = subprocess.Popen(["sh", "-c", command], stdout=subprocess.PIPE,
                                 start_new_session=True)
        running["child"] = child
        for chunk in iter(lambda: child.stdout.read1(4096), b""):
            os.write(master, chunk.replace(b"\n", b"\r\n"))

    def power_down():
        child = running.pop("child", None)
        if child is not None and child.poll() is None:
            os.killpg(child.pid, signal.SIGTERM)
            child.wait()

    def switch(on):
        with lock:
            was = state["output"]
            state["output"] = on
        if on and not was:
            threading.Thread(target=play, daemon=True).start()
        elif was and not on:
            power_down()

    class Plug(http.server.BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def reply(self, code, body, headers=()):
            data = json.dumps(body).encode()
            self.send_response(code)
            for key, value in headers:
                self.send_header(key, value)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def do_GET(self):
            url = urllib.parse.urlsplit(self.path)
            query = urllib.parse.parse_qs(url.query)
            if password is not None:
                auth = self.headers.get("Authorization", "")
                if not (auth.startswith("Digest ") and 'username="admin"' in auth):
                    self.reply(401, {"code": 401}, [(
                        "WWW-Authenticate",
                        'Digest qop="auth", realm="shellyplugus-fake", '
                        'nonce="1", algorithm=SHA-256')])
                    return
            print(f"{url.path} {url.query}", file=sys.stderr, flush=True)
            if url.path == "/rpc/Switch.GetStatus" and query.get("id") == ["0"]:
                with lock:
                    self.reply(200, {"id": 0, "output": state["output"]})
            elif url.path == "/rpc/Switch.Set" and query.get("id") == ["0"] \
                    and query.get("on") in (["true"], ["false"]):
                on = query["on"] == ["true"]
                with lock:
                    was = state["output"]
                switch(on)
                if "toggle_after" in query:
                    delay = float(query["toggle_after"][0])
                    threading.Timer(delay, switch, args=(not on,)).start()
                self.reply(200, {"was_on": was})
            else:
                self.reply(404, {"code": 404, "message": "no such method here"})

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Plug)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    print(f"PORT {server.server_address[1]}", flush=True)
    print(f"SERIAL {slave_path}", flush=True)
    sys.stdin.read()
    server.shutdown()
    power_down()
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
