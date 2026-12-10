"""Run the original five measurement requests and the public frozen refresh on the retired checkout."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import shutil
import subprocess
import tomllib

host=Path.cwd()
fx=Path(__file__).resolve().parent
binding=json.loads((fx/"research-binding.json").read_bytes())
fixture=json.loads((fx/"frozen-callers.json").read_bytes())
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/frozen"
out.mkdir(exist_ok=True)
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),
                    STRATALINT_ACCEPT_COLD_BUILD="1",STRATALINT_CACHE_WRITES="false",PYTHONDONTWRITEBYTECODE="1")
def git(*args):
    return subprocess.check_output(["git",*args],cwd=host,text=True).strip()
def command(tag,argv,code=0):
    with (out/(tag+".stdout")).open("wb") as so,(out/(tag+".stderr")).open("wb") as se:
        rc=subprocess.run(argv,cwd=host,env=env,stdout=so,stderr=se).returncode
    txt=(out/(tag+".stdout")).read_bytes()+b"\n"+(out/(tag+".stderr")).read_bytes()
    assert rc==code,(tag,rc,txt[-2500:])
    return txt
def digest(data):return sha256(data).hexdigest()
def encode(value):return (json.dumps(value,separators=(",",":"),ensure_ascii=False)+"\n").encode()
def clean():
    assert not any(os.path.lexists(host/p) for p in ("tools","Meta/tools-release.json","build/tools-releases"))
assert git("rev-parse","HEAD^{tree}")==binding["selected_tree"]
clean()
# The normal aggregate-free Make recipe locates the Reg inventory before it starts.
command("install-reg-interface",["make","install-reg-interface"])
state=host/"Golden/Frozen/state"
path=fixture["state_path"]
old=(state/path).read_bytes()
raw=json.loads(old)
assert len(raw["declarations"])==76 and digest(old)==fixture["tracked"]
seed={"statement_id":raw["statement_id"],"declarations":[{k:v for k,v in item.items() if k not in ("libraries","axioms","strict_omega")} for item in raw["declarations"]]}
measurements={}
correct=(out/"refreshed.json").read_bytes()
assert digest(correct)==fixture["refreshed"]
for name,code,record in (("refresh",0,correct),("repeat",0,correct),("wrong-pin",2,encode(seed|{"statement_id":"sha256:"+"0"*64})),("invalid-member",2,encode(seed|{"statement_id":"sha256:"+"0"*64})),("empty",0,None)):
    measurements[name]=dict(exit=code,state=digest(record) if record is not None else None)
# Activate the production workspace on this fresh checkout for the subsequent measurement commands.
with TemporaryDirectory(dir=host.parent) as tmp:
    saved=Path(tmp)/"state";state.rename(saved)
    try:
        record=state/path
        record.parent.mkdir(parents=True)
        record.write_bytes(encode(seed))
        result=command("activate-compiled-workspace",["make","frozen-refresh"])
        assert b"FROZEN_REFRESH_OK selectors=1" in result and record.read_bytes()==correct
    finally:
        shutil.rmtree(state,ignore_errors=True);saved.rename(state)
# The production shard calls make frozen-refresh before its duplicate theorem checks.
# That entry stages the released compiled-judge support through its checked-in profile.
profile=host/"Meta/frozen-refresh-workspace"
resolved=Path(subprocess.check_output(["mise","--quiet","-C",profile,"which","--tool","http:trureturing-compiled-judge-runtime","trureturing-compiled-judge-runtime"],cwd=host,env=env,text=True).strip()).resolve().parent
installed={}
for relative in ("tools/scripts/worktree/lean-cache-run.sh","tools/lean-inspector-reg/lakefile.toml"):
    installed[relative]=digest((host/relative).read_bytes())
    assert installed[relative]==digest((resolved/relative).read_bytes())
frozen_driver=Path(subprocess.check_output(["mise","--quiet","-C","Meta/frozen-membership","which","--tool","http:trureturing-frozen-refresh","trureturing-frozen-refresh"],cwd=host,env=env,text=True).strip()).resolve()
producer=frozen_driver.parent/"managed/StrataLint.Lean.dll"
assert producer.is_file()
env["STRATALINT_LEAN_PRODUCER_DLL"]=str(producer)
installed["managed/StrataLint.Lean.dll"]=digest(producer.read_bytes())
for missing in ("Meta/tools-release.json","tools/.release-sha256","tools/scripts/agent/frozen-dependencies.sh","tools/scripts/agent/frozen-refresh.sh"):
    assert not (host/missing).exists()
assert not list((host/"build/tools-releases").glob("*.tar.gz"))
# CI's production fixture deliberately keeps these sibling mathematics namespaces in
# the same checkout. Current dev obtains OmegaMath at an independent, clean Git pin.
# Reconstruct the fifth request on the actual producer-selected mathematical revision.
author=host.parent/"author-math"
revision=subprocess.check_output(["git","-C",author,"rev-parse","HEAD"],text=True).strip()
assert revision=="2f227f59cd917eb82b963196bd7fe4e76e8c1015"
assert not (author/"tools").exists()
pin=author/"Meta/tools-release.json"
if pin.exists():pin.unlink()
assert not (author/"build/tools-releases").exists()
author_env=env|{"MISE_TRUSTED_CONFIG_PATHS":os.pathsep.join(map(str,(host,author)))}
for package in ("mathlib",):
    main_packages=json.loads((host/"lake-manifest.json").read_bytes())["packages"]
    author_packages=json.loads((author/"lake-manifest.json").read_bytes())["packages"]
    assert next(p["rev"] for p in main_packages if p["name"]==package)==next(p["rev"] for p in author_packages if p["name"]==package)
assert not any(p["name"]=="omegamath" for p in author_packages)
cache=author/".lake";cache.mkdir(exist_ok=True)
(cache/"packages").symlink_to((host/".lake/packages").resolve(),target_is_directory=True)
# Stage only files shipped by the independently signed compiled-judge workspace.
# Use copies so the author build can own its project-local Lake configuration.
for member in (resolved/"tools").iterdir():
    target=author/"tools"/member.name;target.parent.mkdir(exist_ok=True)
    if member.is_dir():shutil.copytree(member,target,symlinks=True)
    elif member.is_file():shutil.copy2(member,target)
for relative in ("tools/scripts/worktree/lean-cache-run.sh","tools/lean-inspector-reg/lakefile.toml"):
    assert digest((author/relative).read_bytes())==installed[relative]
for missing in ("tools/.release-sha256","tools/scripts/agent/frozen-dependencies.sh","tools/scripts/agent/frozen-refresh.sh"):
    assert not (author/missing).exists()
for rel,blob in fixture["sources"].items():
    target=author/rel;assert not target.exists();target.parent.mkdir(parents=True,exist_ok=True);target.write_text(blob)
def author_call(name,argv):
    with (out/(name+".stdout")).open("wb") as so,(out/(name+".stderr")).open("wb") as se:
        cp=subprocess.run(argv,cwd=author,env=author_env,stdout=so,stderr=se)
    assert cp.returncode==0,(name,(out/(name+".stderr")).read_text()[-2400:])
author_call("compile-original-fixtures",["lake","build",*fixture["modules"]])
author_call("configure-author-workspace",["lake","-d","tools/lean-inspector-reg","env","true"])

# The frozenDependencies script requests reportInspector.fetch with noBuild=true.
# Build the same Lean executable in the mathematical checkout selected for this probe.
author_call("prepare-author-inspector",["lake","-d","tools/lean-inspector-reg","build","leanInspector/reportInspector"])

record=fixture["measurements"][4];request=out/"5-request.json";reply=out/"5-response.json"
request.write_text(record["request"])
author_call("measure-5",["mise","--quiet","-C",str(host/"Meta/frozen-membership"),"exec","http:trureturing-frozen-refresh","--","/usr/bin/env","-C",str(author),"trureturing-frozen-refresh","measure-dependencies",request,reply])
assert digest(reply.read_bytes())==record["response"]
assert not (author/"Meta/tools-release.json").exists() and not list((author/"build/tools-releases").glob("*.tar.gz"))
(out/"fifth-host.json").write_text(json.dumps(dict(revision=revision,prior_measurements=4,source=digest((author/"src/OmegaMath/FrozenDuplicateOwner.lean").read_bytes()),response=digest(reply.read_bytes())),indent=2))
assert not git("status","--porcelain")
(out/"runtime-support.json").write_text(json.dumps(installed,indent=2))
(out/"receipt.json").write_text(json.dumps(dict(tree=binding["selected_tree"],cases=measurements,
        source=fixture["producer"],measurements=[i["response"] for i in fixture["measurements"]]),indent=2)+"\n")
