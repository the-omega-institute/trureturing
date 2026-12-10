"""Exercise both independently selected routes from the ordinary producer on its pinned real fixture."""
from hashlib import sha256
from pathlib import Path
import json
import os
import platform
import subprocess
import sys
import tomllib

host=Path.cwd()
producer=host.parent/"tools-source"
ordinary=host.parent/"ordinary-host"
fx=host.parent/"controls/.github/fixtures/cache-contract-registrations"
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
out.mkdir(exist_ok=True)
spec=json.loads((fx/"frozen-inputs.json").read_bytes())


def git(folder,*args):
    return subprocess.check_output(["git","-C",folder,*args],text=True).strip()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


assert [git(d,"rev-parse","HEAD") for d in (host,producer,ordinary)] == [spec[k] for k in ("consumer","source","reference")]
driver=producer/spec["path"]
assert digest(driver)==spec["driver"]
# The production contract shard explicitly selects this math checkout in Tools CI.
assert ("ref: "+spec["consumer"]) in (producer/".github/workflows/ci.yml").read_text()
profiles={"77":"Meta/frozen-membership/mise.toml","78":"Meta/frozen-refresh/mise.toml"}
inspector=".config/mise/conf.d/lean-inspector.toml"
for path in (*profiles.values(),inspector):
    assert not (host/path).exists() and digest(ordinary/path)==spec["files"][path]
    (host/path).parent.mkdir(exist_ok=True,parents=True)
    (host/path).write_bytes((ordinary/path).read_bytes())
assert digest(ordinary/"Makefile")==spec["files"]["Makefile"]
# The installed aggregate is present in the producer fixture. Verify the command
# selected on ordinary dev and transplant the exact aggregate-present Make recipe.
assert (ordinary/"Meta/tools-release.json").is_file()
make=(ordinary/"Makefile").read_text()
section=make.split("\nfrozen-refresh:\n",1)[1].split("\n\n",1)[0]
assert section.startswith("ifneq ($(frozen_workspace),)") and section.endswith("\nendif")
aggregate_recipe=section.split("\nelse\n",1)[1].removesuffix("\nendif")
old="\nfrozen-refresh:\n\t@/bin/bash tools/scripts/agent/frozen-refresh.sh\n"
target=host/"Makefile"
current=target.read_text()
assert current.count(old)==1
target.write_text(current.replace(old,"\nfrozen-refresh:\n"+aggregate_recipe+"\n"))
git(host,"add","Makefile",*profiles.values(),inspector)
git(host,"-c","user.name=Qualification","-c","user.email=qualification@localhost","commit","-qm","Use the ordinary dev pins on the contract's production math checkout")
subprocess.run([sys.executable,producer/".github/scripts/install-fixture.py",host],cwd=host,check=True)
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_ACTIVATE_AGGRESSIVE="1",
                    FROZEN_SHARD_DRIVER=str(driver),PYTHONPATH=str(fx))
subprocess.run(["mise","install","http:trureturing-lean-report"],cwd=host,env=env,check=True)
readings={}
for number,path in profiles.items():
    tool="http:trureturing-frozen-refresh"
    mise=["mise","-C",(host/path).parent]
    subprocess.run([*mise,"install",tool],cwd=host,env=env,check=True)
    exe=Path(subprocess.check_output([*mise,"which","--tool",tool,"trureturing-frozen-refresh"],cwd=host,env=env,text=True).strip())
    readings[number]=digest(exe)
    assert readings[number]==spec["binaries"][number]["macos-26" if platform.system()=="Darwin" else "ubuntu-24.04-arm"]
    data=tomllib.loads((host/path).read_text())
    assert data["tools"][tool]["version"]==spec["versions"][number]
historical=["+ tools/scripts/agent/frozen-dependencies.sh ","+ tools/scripts/agent/frozen-refresh.sh"]
selected=["+ mise --quiet -C Meta/frozen-membership exec http:trureturing-frozen-refresh ","+ make frozen-refresh"]
states={}
for label,change,restore in (("selected",None,False),("withdraw-measure","77",False),("restore-measure","77",True),
                             ("withdraw-refresh","78",False),("restored","78",True)):
    if change:
        where=host/profiles[change]
        if restore: where.write_bytes((ordinary/profiles[change]).read_bytes())
        else: where.unlink()
    stage=out/label
    stage.mkdir()
    with (stage/"shard.log").open("wb") as stream:
        proc=subprocess.run([sys.executable,producer/".github/scripts/test-suites.py","contract","frozen"],cwd=host,
                            env=env|{"FROZEN_SHARD_OUTPUT":str(stage)},stdout=stream,stderr=subprocess.STDOUT)
    data=(stage/"shard.log").read_bytes()
    assert proc.returncode==0,(label,data[-6500:])
    lines=data.splitlines()
    calls={p:sum(line.startswith(p.encode()) for line in lines) for p in selected+historical}
    assert calls[selected[0]]==(0 if label=="withdraw-measure" else 5)
    assert calls[historical[0]]==5-calls[selected[0]]
    assert calls[selected[1]]==(0 if label=="withdraw-refresh" else 2)
    assert calls[historical[1]]==2-calls[selected[1]]
    markers=["FROZEN_REFRESH_OK selectors=1","pin or declaration inventory does not match the current report","MergedForward.json","MergedReverse.json","LEDGER_ALIGN selectors_considered=1 changed=0 added=1"]
    assert all(m.encode() in data for m in markers)
    outputs=[digest(stage/(str(i)+"-response.json")) for i in range(1,6)]
    requests=[json.loads((stage/(str(i)+"-request.json")).read_bytes()) for i in range(1,6)]
    assert requests==spec["requests"] and outputs==spec["responses"]
    states[label]=dict(calls=calls,requests=requests,responses=outputs,log=sha256(data).hexdigest())
(out/"measured.json").write_text(json.dumps(dict(source=spec["source"],host=spec["consumer"],ordinary=spec["reference"],
                              profiles=spec["files"],binaries=readings,states=states),indent=2)+"\n")
