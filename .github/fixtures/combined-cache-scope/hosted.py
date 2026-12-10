"""Exercise the one registration on the exact same aggregate-free checkout."""
from pathlib import Path
import json
import os
import platform
import subprocess

here=Path(__file__).resolve().parent
binding=json.loads((here/"combined.json").read_bytes())
out=Path(os.environ["RUNNER_TEMP"])/"combined-cache-scope"
out.mkdir()
root=Path.cwd();env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(root),"MISE_CEILING_PATHS":str(root.parent),
                            "MISE_ACTIVATE_AGGRESSIVE":"1","PYTHONDONTWRITEBYTECODE":"1"}
def git(*args):
    return subprocess.check_output(["git",*args]).decode().strip()
def measure(label,revision):
    git("checkout","-q","--detach",revision)
    assert not git("status","--porcelain") and not (root/"tools").exists() and not (root/"Meta/tools-release.json").exists()
    assert not list((root/"build/tools-releases").glob("*.tar.gz"))
    readings={}
    for mode,argv in (("direct",["make","filemap-conform"]),("registered",["make","ci-unit","UNIT=filemap"])):
        p=subprocess.run(argv,env=env,capture_output=True,timeout=2400)
        for channel in ["stdout","stderr"]:
            (out/f"{label}-{mode}.{channel}").write_bytes(getattr(p,channel))
        lines=(p.stdout+b"\n"+p.stderr).splitlines()
        findings=sorted(line.decode() for line in lines if line.startswith(b"FILEMAP-"))
        assert len(findings)==len(set(findings)) and not any(line.startswith(b"INFRASTRUCTURE_FAILURE") for line in lines)
        assert p.returncode==(2 if findings else 0), (label,mode,p.returncode,p.stderr[-1500:])
        readings[mode]=findings
    assert readings["direct"]==readings["registered"] and not git("status","--porcelain")
    return readings

git("update-ref","refs/remotes/origin/dev",binding["base"])
git("fetch","-q","--depth=1","--no-tags","origin",binding["with_scope"])
before=measure("registered",binding["with_scope"])
after=measure("withdrawn",binding["without_scope"])
restored=measure("restored",binding["with_scope"])
assert restored==before
for mode in ("direct","registered"):
    assert set(before[mode])-set(after[mode])=={binding["finding"]} and not set(after[mode])-set(before[mode])
    assert all(f not in restored[mode] and f not in after[mode] for f in binding["configuration_findings"])
(out/"accepted.json").write_text(json.dumps(dict(binding=binding,runner=platform.system(),arch=platform.machine(),
    states=dict(registered=before,withdrawn=after,restored=restored)))+"\n")
