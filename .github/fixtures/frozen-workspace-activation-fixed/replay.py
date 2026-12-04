"""Exercise the public frozen workspace pin on an isolated registered module."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

host=Path.cwd()
out=Path(os.environ["RUNNER_TEMP"])/"test-scope-replay"
out.mkdir(exist_ok=True)
base,head,back=(os.environ[k] for k in ["TEST_HOST_BASE","TEST_HOST_CANDIDATE","TEST_HOST_ROLLBACK"])
state=host/"Golden/Frozen/state"
mod=Path("D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean.json")
def git(*args):return subprocess.check_output(["git",*args],cwd=host)
assert git("diff","--name-only",base,head).decode().strip()=="Meta/frozen-workspace/mise.toml"
assert git("rev-parse",base+"^{tree}")==git("rev-parse",back+"^{tree}")
original=json.loads((state/mod).read_bytes())
seed=dict(statement_id=original["statement_id"],declarations=[{k:v for k,v in item.items() if k not in ("libraries","axioms","strict_omega")} for item in original["declarations"]])
assert len(seed["declarations"])==76
seed=(json.dumps(seed,ensure_ascii=False,separators=(",",":"))+"\n").encode()
rows=[]
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent))
def run(mode,revision,expected):
    folder=out/mode;folder.mkdir()
    # Empty and invalid paths return before entering compilation in the driver.
    with (folder/"make.log").open("wb") as stream:
        code=subprocess.run(["make","frozen-refresh"],cwd=host,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
    log=(folder/"make.log").read_text(errors="replace")
    assert expected in log,(mode,code,log[-1800:])
    assert code==(0 if mode=="empty" else 2)
    record=state/mod
    if record.exists():assert record.read_bytes()==seed
    assert not (host/"Meta/tools-release.json").exists() and not (host/"tools/StrataLint.Cli/StrataLint.Cli.csproj").exists()
    assert not list((host/"build/tools-releases").glob("*.tar.gz"))
    rows.append(dict(case=mode,revision=revision,exit=code,state=hashlib.sha256(seed).hexdigest() if record.exists() else None,signature=expected))
    print(rows[-1],flush=True)

# This hosted worktree is disposable. The live inputs remain available in the backup.
staging=Path(tempfile.mkdtemp(prefix="workspace-fixture-",dir=host.parent))
git("switch","--quiet","--detach",base)
assert not (host/"tools/lean-inspector/build_inputs.py").exists()
assert not (host/"build/tools-releases").exists()
if (host/"tools").exists():(host/"tools").rename(staging/"source-directories")
(host/"Meta/tools-release.json").rename(staging/"aggregate-pin")
state.rename(staging/"full-state")
(state/mod).parent.mkdir(parents=True)
(state/mod).write_bytes(seed)
missing="lean-cache-run.sh: No such file"
refusal="Meta/tools-release.json: required registration has no files"
run("original",base,missing)
git("switch","--quiet","--detach",head)
run("candidate",head,refusal)
run("warm",head,refusal)
launcher=host/"tools/scripts/worktree/lean-cache-run.sh"
content=launcher.read_bytes()
launcher.write_bytes(content+b"\n# controlled modification\n")
run("collision",head,"runtime file collision")
launcher.write_bytes(content)
manifest=host/"lean-report-inputs.json"
original_manifest=manifest.read_bytes()
anchor=b'{"pattern": "Meta/tools-release.json", "optional": false}'
assert original_manifest.count(anchor)==1
manifest.write_bytes(original_manifest.replace(anchor,b'{"pattern": "Meta/frozen-workspace/mise.toml", "optional": false}'))
run("scope-pin-experiment",head,"tools/StrataLint.Engine/**/*.cs: required registration has no files")
manifest.write_bytes(original_manifest)
(state/"Bad.lean.json").symlink_to(state/mod)
run("invalid-member",head,"FROZEN_REFRESH_INVALID state path")
(state/"Bad.lean.json").unlink()
(state/mod).unlink()
run("empty",head,"FROZEN_REFRESH_OK selectors=0")
(state/mod).write_bytes(seed)
git("switch","--quiet","--detach",back)
run("warm-single-pin-rollback",back,refusal)
(host/"tools").rename(staging/"installed-workspace")
run("cold-single-pin-rollback",back,missing)
(out/"results.json").write_text(json.dumps(rows,indent=2)+"\n")
