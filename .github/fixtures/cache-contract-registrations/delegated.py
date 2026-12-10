"""Record fresh requests from the historical and installed launchers under the same delegated service."""
from pathlib import Path
import json
import os
import subprocess
import sys
import time

old = Path(sys.argv[1])
output = Path(sys.argv[2])
parent = Path(sys.argv[sys.argv.index("--cgroup-parent") + 1])
sys.path.insert(0, str(old))
import request_cgroup as cg

def swaps():
    values = dict(line.split() for line in Path("/proc/vmstat").read_text().splitlines())
    return {name: int(values[name]) for name in cg.PAGING}

rows = []
for name, binary in zip(("historical", "installed", "restored"), sys.argv[3:6]):
    with cg.sample(parent) as (group, data):
        before = swaps()
        start = time.monotonic()
        proc, pid = cg.launch(group, binary, [sys.executable, "-I", "-c",
            "from pathlib import Path; print(Path('/proc/self/cgroup').read_text().strip())"], os.environ)
        status = proc.wait()
        assert status == 0
        after = swaps()
        elapsed = time.monotonic() - start
        cg.finish(group, data, pid, status, start, elapsed, before, after, swaps)
        row = dict(scope=218, round=0, run=os.environ["GITHUB_RUN_ID"], integration="withdraw-benchmark",
                   seconds=elapsed, swap_pages={k:after[k] - before[k] for k in before}, request_cgroup=data)
        assert isinstance(cg.attributed(row), bool)
        rows.append(row)
cg.validate_set(rows)
output.write_text(json.dumps(rows, indent=2))
