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
out.mkdir()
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
with TemporaryDirectory(dir=host.parent) as tmp:
    saved=Path(tmp)/"state"
    state.rename(saved)
    record=state/path
    try:
        record.parent.mkdir(parents=True)
        record.write_bytes(encode(seed))
        measurements={}
        def run_case(name,code,marker):
            text=command("refresh-"+name,["make","frozen-refresh"],code)
            assert marker in text,(name,text[-1600:])
            measurements[name]={"exit":code,"state":digest(record.read_bytes()) if record.exists() else None}
        run_case("refresh",0,b"FROZEN_REFRESH_OK selectors=1")
        correct=record.read_bytes()
        assert digest(correct)==fixture["refreshed"]
        (out/"refreshed.json").write_bytes(correct)
        ts=record.stat().st_mtime_ns
        run_case("repeat",0,b"FROZEN_REFRESH_OK selectors=1")
        assert record.read_bytes()==correct and record.stat().st_mtime_ns==ts
        wrong=encode(seed|{"statement_id":"sha256:"+"0"*64})
        record.write_bytes(wrong)
        ts=record.stat().st_mtime_ns
        run_case("wrong-pin",2,b"pin or declaration inventory does not match")
        assert record.read_bytes()==wrong and record.stat().st_mtime_ns==ts
        (state/"Bad.lean.json").symlink_to(record)
        run_case("invalid-member",2,b"FROZEN_REFRESH_INVALID state path")
        (state/"Bad.lean.json").unlink();record.unlink()
        run_case("empty",0,b"FROZEN_REFRESH_OK selectors=0")
    finally:
        if state.exists():shutil.rmtree(state)
        saved.rename(state)
assert not git("status","--porcelain")
# The production shard calls make frozen-refresh before its duplicate theorem checks.
# That entry stages the released compiled-judge support through its checked-in profile.
profile=host/"Meta/frozen-refresh-workspace"
resolved=Path(subprocess.check_output(["mise","--quiet","-C",profile,"which","--tool","http:trureturing-compiled-judge-runtime","trureturing-compiled-judge-runtime"],cwd=host,env=env,text=True).strip()).resolve().parent
installed={}
for relative in ("tools/scripts/worktree/lean-cache-run.sh","tools/lean-inspector-reg/lakefile.toml"):
    installed[relative]=digest((host/relative).read_bytes())
    assert installed[relative]==digest((resolved/relative).read_bytes())
for missing in ("Meta/tools-release.json","tools/.release-sha256","tools/scripts/agent/frozen-dependencies.sh","tools/scripts/agent/frozen-refresh.sh"):
    assert not (host/missing).exists()
assert not list((host/"build/tools-releases").glob("*.tar.gz"))
# The producer's exact compiled duplicate-theorem probes have no Mathlib imports.
# Their bytes are generated locally by the frozen producer's actual fixture writer.
lake=host/"lakefile.toml"
old_lake=lake.read_bytes()
added=[]
try:
    command("resolve-pinned-packages",["lake","env","true"])
    package=host/".lake/packages/omegamath"
    assert subprocess.check_output(["git","-C",package,"rev-parse","HEAD"],text=True).strip()=="c64650600c048fead65474535c97ea3586d63c28"
    libs={v["name"] for v in tomllib.loads(old_lake.decode())["lean_lib"]}
    with lake.open("a") as f:
        for n in ("OmegaChecks",):
            if n not in libs:f.write(f'\n[[lean_lib]]\nname = "{n}"\nsrcDir = "src"\n')
    for rel,blob in fixture["sources"].items():
        path=(package if rel.startswith("src/OmegaMath/") else host)/rel
        assert not path.exists()
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_text(blob);added.append(path)
    command("compile-probes",["lake","build",*fixture["modules"]])
    tool="http:trureturing-frozen-refresh"
    for i,record in enumerate(fixture["measurements"],1):
        request=out/f"{i}-request.json"
        reply=out/f"{i}-response.json"
        request.write_text(record["request"])
        command("measure-"+str(i),["mise","--quiet","-C","Meta/frozen-membership","exec",tool,"--",
                    "/usr/bin/env","-C",str(host),"trureturing-frozen-refresh","measure-dependencies",request,reply])
        assert digest(reply.read_bytes())==record["response"]
finally:
    lake.write_bytes(old_lake)
    for path in added:path.unlink()
assert not git("status","--porcelain")
(out/"runtime-support.json").write_text(json.dumps(installed,indent=2))
(out/"receipt.json").write_text(json.dumps(dict(tree=binding["selected_tree"],cases=measurements,
        source=fixture["producer"],measurements=[i["response"] for i in fixture["measurements"]]),indent=2)+"\n")
