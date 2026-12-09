"""Capture retired-host caller material and verify it against pinned public releases."""
from pathlib import Path
import json
import os
import runpy
import subprocess

fixture = Path(__file__).resolve().parent
rules = runpy.run_path(str(fixture / "provenance.py"))


def begin(root, out):
    events = out / "aggregate-events.jsonl"
    events.touch(exist_ok=False)
    watcher = subprocess.Popen(["node", fixture / "watch.cjs", root, events],
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    if watcher.stdout.readline() != b"ready\n":
        raise RuntimeError("aggregate file event subscription failed")
    return watcher


def finish(watcher, out, known_digests):
    watcher.stdin.close()
    if watcher.wait(timeout=15) != 0:
        raise RuntimeError("aggregate file event subscription failed")
    events = [json.loads(line) for line in (out / "aggregate-events.jsonl").read_text().splitlines()]
    cache = Path("build/tools-releases")
    final = {"tools":Path("tools").is_dir(),"lock":Path("Meta/tools-release.json").is_file(),
             "stamp":Path("tools/.release-sha256").is_file(),"archives":{p.name:rules["sha"](p) for p in cache.glob("*.tar.gz")}}
    provenance = rules["attribution"](Path("tools"),rules["archive_observations"](events,final["archives"]))
    commands = {}
    for log in sorted(list(out.glob("*.stdout")) + list(out.glob("*.stderr"))):
        with log.open("rb") as stream:
            indicators=[line.decode(errors="replace").strip() for line in stream if rules["AGGREGATE_LOG"].search(line)]
        commands[log.name]={"aggregate_indicators":indicators}
    row = {"events":events,"final":final,"commands":commands,"provenance":provenance}
    problems = []
    def check(ok, detail):
        if not ok:
            problems.append(detail)
    origins = rules["check_active_materials"](row,"omega-consumer",set(known_digests),check)
    (out/"material-provenance.json").write_text(json.dumps({"rows":row,"summary":origins,"failures":problems},indent=2)+"\n")
    return problems
