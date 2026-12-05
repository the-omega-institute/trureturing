"""Record the actual Make gate bindings without repeating the measured full gate."""
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys

VARIABLES = (
    "TRURETURING_ADMISSION",
    "TRURETURING_SOURCE_ADMISSION",
    "TRURETURING_DELTA_ADMISSION",
    "TRURETURING_SCRIBE_PROJECTION",
    "TRURETURING_DELTA_SCRIBE_PROJECTION",
    "TRURETURING_PROGRAM_WORKSPACE",
    "TRURETURING_ENGINEERING_PROJECT_FILES",
)

if sys.argv[1:] == ["--emit"]:
    from shutil import which
    print(json.dumps({name: os.environ.get(name) for name in VARIABLES}
                     | {"caller": which("trureturing-ci-check")}, sort_keys=True))
    raise SystemExit(0)


def capture(host, env, out, refs):
    from topology_provenance import sha
    from topology_results import write
    dry = ["make", "-n", "gate", "BASE=" + refs["base"], "PURPOSE=pull-request"]
    tail = 'trureturing-ci-check local-gate "$GATE_BASE" "$GATE_PURPOSE"'
    recipe = subprocess.run(dry, cwd=host, env=env, capture_output=True, check=True).stdout.decode()
    line, = (line for line in recipe.splitlines() if line.endswith(tail))
    assert line.startswith("MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/current-admission exec ")
    assert re.search(r'-- /usr/bin/env -C "[^"]+" ' + re.escape(tail) + r'$', line)
    probe = shlex.join([sys.executable, "-B", str(Path(__file__).resolve()), "--emit"])
    argv = ["/bin/bash", "-ec", line.removesuffix(tail) + probe]
    stdout, stderr = (out / ("bindings." + ext) for ext in ("stdout", "stderr"))
    with stdout.open("wb") as a, stderr.open("wb") as b:
        result = subprocess.run(argv, cwd=host, env=env, stdout=a, stderr=b)
    info = dict(argv=argv, recipe=line, exit=result.returncode,
                stdout_sha256=sha(stdout), stderr_sha256=sha(stderr))
    if result.returncode == 0:
        info["paths"] = json.loads(stdout.read_bytes())
        info["file_sha256"] = {
            name: sha(Path(path)) for name, path in info["paths"].items() if path
        }
    write(out / "bindings.json", info)
    result.check_returncode()
    return info
