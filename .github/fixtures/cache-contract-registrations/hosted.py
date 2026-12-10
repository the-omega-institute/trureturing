"""Measure both public FILEMAP entries at each reviewed registration change."""
import json
import os
from pathlib import Path
import platform
import subprocess

fixture = Path(__file__).resolve().parent
plan = json.loads((fixture / "binding.json").read_bytes())
host = Path.cwd()
out = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations"
out.mkdir()
env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
                    "MISE_ACTIVATE_AGGRESSIVE": "1", "PYTHONDONTWRITEBYTECODE": "1"}

def git(*args, **kwargs):
    return subprocess.check_output(["git", *args], **kwargs).decode().strip()

def measure(label, expected):
    assert not git("status", "--porcelain")
    assert not (host / "tools").exists() and not (host / "Meta/tools-release.json").exists()
    assert not list((host / "build/tools-releases").glob("*.tar.gz"))
    for target, argv in (("direct", ["make", "filemap-conform"]), ("registered", ["make", "ci-unit", "UNIT=filemap"])):
        proc = subprocess.run(argv, cwd=host, env=env, capture_output=True)
        (out / (label + "-" + target + ".stdout")).write_bytes(proc.stdout)
        (out / (label + "-" + target + ".stderr")).write_bytes(proc.stderr)
        lines = (proc.stdout + b"\n" + proc.stderr).splitlines()
        observed = sorted(line.decode() for line in lines if line.startswith(b"FILEMAP-"))
        assert not any(line.startswith(b"INFRASTRUCTURE_FAILURE") for line in lines)
        assert proc.returncode == 2 and observed == sorted(expected), (label,target,len(observed),len(expected))
    assert not git("status", "--porcelain")
    return len(expected)

assert git("rev-parse", "HEAD") == plan["original"]
git("update-ref", "refs/remotes/origin/dev", plan["base"])
queue=json.loads((fixture/'queue.json').read_bytes())
for item in plan['steps']:
    git('apply','--index','--',str(fixture/(str(item['pr'])+'.patch')))
    assert git('write-tree')==item['tree']
    git('-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm','Apply the previously verified cache component '+str(item['pr']))
previous=git('rev-parse','HEAD')
assert git('rev-parse','HEAD^{tree}')==queue['previous_tree']
counts={'previous':measure('previous',queue['baseline'])}
git('apply','--index','--',str(fixture/'queue.patch'))
assert git('write-tree')==queue['selected_tree']
git('-c','user.name=Qualification','-c','user.email=qualification@localhost','commit','-qm','Install the separately released xUnit queue fixture')
counts['selected']=measure('selected',queue['selected'])
git('checkout','-q','--detach',previous)
assert git('rev-parse','HEAD^{tree}')==queue['previous_tree']
counts['rollback']=measure('rollback',queue['baseline'])
(out/'accepted.json').write_text(json.dumps(dict(platform=platform.system(),arch=platform.machine(),counts=counts,trees=[queue['previous_tree'],queue['selected_tree'],queue['previous_tree']]),indent=2)+'\n')
