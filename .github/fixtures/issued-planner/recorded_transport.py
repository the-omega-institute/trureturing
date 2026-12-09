"""Use fixed public assets and the producer's own in-memory transport at the external IO boundary."""
import hashlib
import io
import json
import os
from pathlib import Path
import sys
import tarfile

host=Path.cwd()
data=Path(os.environ["REPLAY_DATA"])
temp=Path(os.environ["RUNNER_TEMP"])
scenario=os.environ["REPLAY_CASE"]
source=os.environ["REPLAY_SOURCE"]
args=sys.argv[1:]
assert args[0]=="-B" and args[1]=="tools/scripts/worktree/lean_module_cache.py" and args[2]=="plan",args
(temp/"invocation.json").write_text(json.dumps(args))
sys.path.insert(0,str(host/"tools/scripts/worktree"))
sys.path.insert(1,str(host/"build/ref-test"))
import lean_artifact_inventory as inventory
import lean_generation_plan as legacy
import lean_generation_index as index
import lean_module_cache as cache
import lean_module_dag as dag
import lean_module_remote as transport
import lean_release_index as frames
from test_lean_module_cache import MemoryRemote

snapshot=json.loads((data/"issued.json").read_bytes())
assert snapshot["source"]==source
names=json.loads(os.environ["REPLAY_NAMES"])
modules={}
for name in names:
    package,relative,build,extra,cond,shared,plugin=snapshot["compiler_dag"]["modules"][name]
    modules[name]=inventory.Module(package,Path(relative),Path(build),tuple(map(Path,extra)),cond,tuple(map(Path,shared)),plugin)
targets={n:{k:v for k,v in snapshot["targets"][n].items() if k!="shard"} for n in names}
assert targets[names[0]]["deps"]==[] and targets[names[1]]["deps"]==names[:1]
class RecordingStore(MemoryRemote):
    def save_publication_layout(self, version, layout, name=None):
        key=(version,name) if name else version
        assert self.publications.setdefault(key,layout) == layout

remote=RecordingStore()
if scenario in ("issued","wrong-source"):
    remote.publications[(snapshot["version"],transport.COMPILER_PLAN)]=dict(snapshot,source="f"*40) if scenario=="wrong-source" else snapshot
else:
    assert scenario in ("cold-empty","cold-verified-frame")
    cache.checkout_targets=lambda root,kind:(modules,targets)
    cache.publication_mathlib=lambda root:(snapshot["mathlib"],snapshot["mathlib_version"])
    # Replay the recorded platform and module inputs since this CPU is not the historical publisher.
    old=dag.module_snapshot
    def recorded(root,observed,selected):
        assert set(selected)==set(observed)==set(names)
        return dict(modules={n:snapshot["compiler_dag"]["modules"][n] for n in selected},
                    files=snapshot["compiler_dag"]["files"],environment=snapshot["compiler_dag"]["environment"])
    dag.module_snapshot=recorded
    # Generation source keys and config projection come from the actual two Lean files.
    legacy.package_inputs=lambda root:(hashlib.sha256(json.dumps(snapshot["compiler_dag"]["environment"]).encode()).hexdigest(),{"trureturing":{"name":"trureturing"}})
    domain, config=legacy.package_inputs(host)
    criteria=legacy.module_targets(host,modules,{n:set(r["deps"]) for n,r in targets.items()})
    first=names[0]
    info=json.loads((data/"confirmed-shard.json").read_text())
    assert info["module"]==first
    material=[]
    build=host/inventory.PROJECT_BUILD
    build.mkdir(parents=True,exist_ok=True)
    with tarfile.open(data/"confirmed-shard.tar.gz") as tar:
        for name in sorted(info["paths"]):
            entry=tar.getmember(name)
            tar.extract(entry,build,filter="data")
            material.append(inventory.Artifact(Path(name),entry.mode,entry.size,first,"lean"))
    payload=io.BytesIO()
    frame=frames.write_frame(host,modules,first,material,payload,None,stable_timestamps=True)
    packed=payload.getvalue()
    digest=hashlib.sha256(packed).hexdigest()
    checkpoint={"source":source,"targets":{first:{**criteria[first],"paths":frame["paths"],"volume":digest,
        "offset":0,"bytes":len(packed),"sha256":digest}},"volumes":{digest:len(packed)}}
    index.validate(checkpoint,complete=False)
    class FirstGeneration:
        def confirmed_volumes(self,sizes):
            assert not sizes or sizes=={digest:len(packed)}
            assert hashlib.sha256(packed).hexdigest()==digest
            return sizes
    def open_generation(root):
        (temp/"legacy-provider").write_text(digest)
        if scenario=="cold-empty":
            raise ValueError("no first-generation checkpoint at the selected protected domain")
        return FirstGeneration()
    def available(remote,requested_domain,requested):
        assert requested_domain==domain and criteria[first]["key"] in requested
        yield checkpoint
    legacy.checkpoints.remote_for=open_generation
    legacy.checkpoints.discover=available

transport.Remote=lambda *args,**kwargs:remote
sys.argv=[args[1],*args[2:]]
raise SystemExit(cache.run())
