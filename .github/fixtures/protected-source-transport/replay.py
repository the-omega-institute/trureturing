"""Exercise the protected source job's exact transport verification on the pin change."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

work = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
kind = os.environ["CHECKOUT_KIND"]
before = os.environ["PINNED_HOST"]
after = os.environ["RETIRED_HOST"]
def git(*args):
    return subprocess.check_output(["git", *args])
def sha(content):
    return hashlib.sha256(content).hexdigest()
head = git("rev-parse","HEAD").decode().strip()
assert head == (before if kind == "historical" else after)
assert not git("status","--porcelain") and not Path("tools").exists()
changed = git("diff","--name-only","-z",before,after)
assert changed == b"Meta/tools-release.json\0"
(Path(os.environ["RUNNER_TEMP"])/"changed-paths").write_bytes(changed)
workflow = Path(".github/workflows/ci-current.yml").read_text()
source = re.search(r"^  source:\n(.*?)(?=^  [a-zA-Z0-9_-]+:\n)",workflow,re.M|re.S)
assert source is not None
workflow = source.group(1)
start = "      - name: Verify the changed generation transport\n        shell: bash\n        run: |\n"
end = "      - name: Cache the tools used by the protected base snapshot\n"
assert workflow.count(start)==1 and workflow.count(end)==1
raw = workflow.split(start)[1].split(end)[0].splitlines()
assert all(line.startswith("          ") for line in raw)
shell = "\n".join(line[10:] for line in raw) + "\n"
groups = re.findall(r"^if .*?^fi\n",shell,re.M|re.S)
assert len(groups) == 4 and "".join(groups)==shell
rows = {}
def record(key, argv):
    with (out/(key+".stdout")).open("wb") as stdout, (out/(key+".stderr")).open("wb") as stderr:
        result = subprocess.run(argv,stdout=stdout,stderr=stderr)
    rows[key] = {"exit":result.returncode,"stdout_sha256":sha((out/(key+".stdout")).read_bytes()),"stderr_sha256":sha((out/(key+".stderr")).read_bytes())}
    (out/"results.json").write_text(json.dumps(dict(kind=kind,head=head,rows=rows),indent=2)+"\n")
    return result.returncode
install = record("install",["python3",".github/scripts/install-tools.py"])
if kind == "historical":
    pin = json.loads(Path("Meta/tools-release.json").read_bytes())
    assert install == 0 and Path("tools/.release-sha256").read_text().strip()==pin["sha256"]
    archive = Path("build/tools-releases")/(pin["sha256"]+".tar.gz")
    with archive.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()==pin["sha256"]
else:
    assert install != 0 and "Meta/tools-release.json" in (out/"install.stderr").read_text()
for i, section in enumerate(groups,1):
    path = out/f"group-{i}.bash"
    path.write_text(section)
    record(f"group-{i}",["bash","--noprofile","--norc","-ex","-o","pipefail",path])
if kind=="retired":
    assert not Path("tools/.release-sha256").exists() and not list(Path("build/tools-releases").glob("*.tar.gz"))
(out/"receipt.json").write_text(json.dumps(dict(kind=kind,head=head,base=before,retired=after,selected=changed[:-1].decode(),
    source_step_sha256=sha(shell.encode()),whole_step_first_failure=next((k for k,v in rows.items() if k.startswith('group-') and v['exit']),None),rows=rows),indent=2)+"\n")
