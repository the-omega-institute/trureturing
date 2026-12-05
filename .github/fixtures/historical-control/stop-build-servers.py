import json
import os
from pathlib import Path
import subprocess
import sys
import time

def servers():
    rows = subprocess.check_output(["ps", "-u", str(os.getuid()), "-o", "pid=,comm=,args="], text=True)
    found = {}
    for row in rows.splitlines():
        fields = row.split(None, 2)
        if len(fields) != 3:
            continue
        pid, command, args = fields
        if command in ("dotnet", "MSBuild", "VBCSCompiler"):
            parts = args.lower().split()
            if any(Path(p).name in ("vbcscompiler", "vbcscompiler.dll") for p in parts):
                found[pid] = "VBCSCompiler"
            elif any("nodemode:" in p for p in parts) and any(Path(p).name == "msbuild.dll" for p in parts):
                found[pid] = "MSBuild"
    return found

label = sys.argv[1]
before = servers()
start = time.monotonic()
result = subprocess.run(["dotnet", "build-server", "shutdown"])
seconds = time.monotonic() - start
after = servers()
while after and time.monotonic() - start - seconds < 10:
    time.sleep(0.2)
    after = servers()
data = dict(release=label, controller=os.environ["GITHUB_SHA"], candidate=os.environ["CANDIDATE_SHA"],
            command=["dotnet", "build-server", "shutdown"], exit_code=result.returncode,
            command_seconds=seconds, elapsed_seconds=time.monotonic() - start, before=before, after=after)
encoded = json.dumps(data, sort_keys=True)
print(encoded, flush=True)
(Path(os.environ["RUNNER_TEMP"]) / "bench" / f"build-server-{label}.json").write_text(encoded + "\n")
if result.returncode or after:
    raise SystemExit(result.returncode or 1)
