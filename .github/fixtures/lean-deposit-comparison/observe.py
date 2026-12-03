#!/usr/bin/env python3
"""Record the arguments and status of real Make, mise and .NET child processes."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

tool = Path(sys.argv[0]).name
args = sys.argv[1:]
real = os.environ[f"DEPOSIT_REAL_{tool.upper()}"]
capture = Path(os.environ["DEPOSIT_CAPTURE"])
event = {"tool": tool, "argv": args}

if tool == "make" and args and args[0] in ("lean-report-prepare", "lean-report-scoped", "emit"):
    event["operation"] = args[0]
    if args[0] == "emit":
        manifest = Path(next(a.removeprefix("PATHS=") for a in args if a.startswith("PATHS=")))
        event["paths_hex"] = manifest.read_bytes().hex()
elif tool == "mise" and "http:trureturing-lean-deposit" in args:
    event["operation"] = "native-entry"
elif tool == "dotnet" and args[:1] == ["run"] and "--" in args:
    child = args[args.index("--") + 1:]
    if child and child[0] in ("deposit-header-check", "ledger-frozen", "ledger-align"):
        event["operation"] = child[0]
        event["cli_args"] = child[1:]
        event["report"] = os.environ.get("STRATALINT_LEAN_REPORT")
elif tool == "dotnet" and args[1:2] in (["emit-selected"], ["emit"]):
    event["operation"] = "scribe-emit-selected" if args[1] == "emit-selected" else "scribe-render"
    event["report"] = os.environ.get("STRATALINT_LEAN_REPORT")
    if args[1] == "emit" and event["report"]:
        with Path(event["report"]).open("rb") as report:
            event["report_sha256"] = hashlib.file_digest(report, "sha256").hexdigest()
    with Path(args[0]).open("rb") as assembly:
        event["assembly_sha256"] = hashlib.file_digest(assembly, "sha256").hexdigest()

if "operation" not in event:
    os.execv(real, [real, *args])

event["exit"] = subprocess.run([real, *args]).returncode
record = (json.dumps(event, sort_keys=True) + "\n").encode()
fd = os.open(capture / "children.jsonl", os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
try:
    os.write(fd, record)
finally:
    os.close(fd)
sys.exit(event["exit"] if event["exit"] >= 0 else 128 - event["exit"])
