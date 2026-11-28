#!/usr/bin/env python3
"""Observe selected commands inside the hosted current check."""

import json
import os
from pathlib import Path
import re
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time

COMMANDS = ("dotnet", "lake")
PROGRESS = re.compile(rb"\[(\d+)/(\d+)\]\s+(?:\(Optional\) )?(Built|Replayed) ([A-Za-z0-9_.:/@+'-]+)")
TOOLS = {"leanInspector/inputDiscovery", "leanInspector/reportInspector"}


def identify(name, args):
    if name == "dotnet":
        if "with-cache-reader" in args:
            return "cache-reader", None
        if "lean-utility-input" in args and "--targets" in args:
            targets = args[args.index("--targets") + 1].split()
            return ("utility-scope" if "--scope" in args else "utility"), len(targets)
    if name == "lake":
        if "leanInspector/reportScope" in args:
            request = Path(args[args.index("leanInspector/reportScope") + 1])
            try:
                count = len(json.loads(request.read_bytes())["roots"])
            except (OSError, ValueError, KeyError, TypeError):
                count = None
            return "reportScope", count
        if "build" in args and TOOLS.issubset(args):
            return "prepare-build", len(args) - args.index("build") - 1
    return None, None


def wrapped(name, args):
    tool = os.environ["PREPARE_PHASE_" + name.upper()]
    phase, count = identify(name, args)
    if phase is None:
        os.execv(tool, [tool, *args])
    started = time.monotonic()
    channel = socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM)
    address = os.environ["PREPARE_PHASE_SOCKET"]

    def emit(event, **fields):
        row = dict(phase=phase, event=event, tool=name, pid=os.getpid(),
                   elapsed_s=round(time.monotonic() - started, 3), **fields)
        try:
            channel.sendto(json.dumps(row).encode(), address)
        except OSError:
            pass

    emit("start", targets=count)
    if phase == "prepare-build":
        args = ["--log-level=info" if arg == "--log-level=error" else arg for arg in args]
    output = {"stdout": subprocess.PIPE, "stderr": subprocess.PIPE} if phase == "prepare-build" else {}
    child = subprocess.Popen([tool, *args], **output)

    def forward(signum, _):
        child.send_signal(signum)

    for sig in (signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, forward)
    progress = {}
    last_report = 0
    lock = threading.Lock()

    def copy(stream, destination):
        nonlocal last_report
        for line in stream:
            destination.write(line)
            destination.flush()
            match = PROGRESS.search(line)
            if match:
                with lock:
                    done, total, action, target = (v.decode() for v in match.groups())
                    progress.update(done=int(done), total=int(total), action=action, target=target)
                    if time.monotonic() - last_report >= 15:
                        emit("progress", **progress)
                        last_report = time.monotonic()

    relays = []
    if output:
        for source, dest in ((child.stdout, sys.stdout.buffer), (child.stderr, sys.stderr.buffer)):
            relay = threading.Thread(target=copy, args=(source, dest))
            relay.start()
            relays.append(relay)
    result = child.wait()
    for relay in relays:
        relay.join()
    emit("finish", raw_exit=result, **progress)
    return result if result >= 0 else 128 - result


def observed(args):
    # Keep the socket address short enough on both hosted Linux and local macOS.
    with tempfile.TemporaryDirectory(prefix="prep-", dir="/tmp") as directory:
        base = Path(directory)
        address = str(base / "events")
        env = dict(os.environ, PREPARE_PHASE_SOCKET=address)
        for name in COMMANDS:
            path = shutil.which(name)
            if not path:
                raise FileNotFoundError(name)
            env["PREPARE_PHASE_" + name.upper()] = os.path.abspath(path)
            (base / name).symlink_to(Path(__file__).resolve())
        env["PATH"] = str(base) + os.pathsep + env["PATH"]
        with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as events:
            events.bind(address)

            def receive():
                while data := events.recv(4096):
                    print("LEAN_PREPARE_PHASE " + data.decode(), file=sys.stderr, flush=True)

            consumer = threading.Thread(target=receive)
            consumer.start()
            try:
                return subprocess.run(args, env=env).returncode
            finally:
                with socket.socket(socket.AF_UNIX, socket.SOCK_DGRAM) as closer:
                    closer.sendto(b"", address)
                consumer.join()


if __name__ == "__main__":
    command = Path(sys.argv[0]).name
    code = wrapped(command, sys.argv[1:]) if command in COMMANDS else observed(sys.argv[1:])
    sys.exit(code if code >= 0 else 128 - code)
