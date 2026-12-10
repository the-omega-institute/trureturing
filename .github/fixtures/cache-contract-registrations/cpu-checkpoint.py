"""Resume an old Python CPU checkpoint through the experiments Make entry."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import sqlite3
import subprocess
import tempfile
from datetime import datetime, timedelta, timezone

work = Path(os.environ["GITHUB_WORKSPACE"])
host = Path.cwd()
archive = work / "corpus/docs/reports/prime-slab-q23-q29-q31-20260914"
original = work / "original"
experiments = work / "trureturing-experiments"
evidence = Path(os.environ["RUNNER_TEMP"]) / "cache-contract-registrations" / "cpu-checkpoint"
evidence.mkdir(exist_ok=True)
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def run(stage, args, cwd):
    res = subprocess.run(args, cwd=cwd, capture_output=True, env=env, timeout=1800)
    for suffix, buf in [("stdout", res.stdout), ("stderr", res.stderr)]:
        (evidence / f"{stage}.{suffix}").write_bytes(buf)
    if res.returncode:
        raise RuntimeError((stage, res.returncode, res.stderr[-1000:]))
    return res.stdout.decode()
def state(output):
    with sqlite3.connect(output / "results.sqlite3") as db:
        assert db.execute("PRAGMA integrity_check").fetchone() == ("ok",)
        boxes = dict(db.execute("SELECT id,document FROM boxes"))
        nodes = dict(db.execute("SELECT key,document FROM nodes"))
        ids = dict(db.execute("SELECT id,document FROM producers"))
        return boxes, nodes, ids

manifest = json.loads((archive / "experiment.json").read_bytes())
assert sha(archive / "experiment.json") == "9d2ca1d1bea363ebae2c06a443ce8815035695aec832be901816a0534f63cff4"
scientific = manifest["scientific_input"]
evaluator = scientific["source_bindings"][-1]
assert sha(original / evaluator["path"]) == sha(experiments / evaluator["path"]) == evaluator["sha256"]
theory = scientific["source_bindings"][0]
assert sha(work/"theory"/theory["path"]) == theory["sha256"]
shards = []
for shard in manifest["representation"]["shards"]:
    assert sha(archive / shard["path"]) == shard["sha256"]
    shards.append({k:shard[k] for k in ("path","prime_support","sha256","reconstructed_jsonl_sha256")})
scientific["corpus_bindings"] = dict(repository="the-omega-institute/trureturing-experiments",
                                    revision="548946cde1534c491e52e016f9eda9adadea7ae9",
                                    manifest_sha256=sha(archive/"experiment.json"), shards=shards)
env = os.environ | {"SOURCE_THEORIES_DIR":str(work/"theory"),
                    "PYTHONDONTWRITEBYTECODE":"1"}
with tempfile.TemporaryDirectory(dir=host, prefix="pilot with spaces ") as scratch:
    scratch = Path(scratch)
    inp = scratch / "scientific input.json"
    inp.write_text(json.dumps(scientific, sort_keys=True, separators=(",",":"))+"\n")
    def pilot(stage, command, cwd, output, limit):
        args = ["CPU_SLAB_PHASE=pilot", "CPU_SLAB_BOXES="+str(limit),
                "CPU_SLAB_INPUT="+os.path.relpath(inp,cwd), "CPU_SLAB_SHA="+sha(inp),
                "CPU_SLAB_OUTPUT="+os.path.relpath(output,cwd),
                "CPU_SLAB_DEADLINE="+(datetime.now(timezone.utc)+timedelta(minutes=15)).isoformat()]
        stdout = run(stage, command+["prime-slab-cpu"]+args, cwd)
        report, = [json.loads(s) for s in stdout.splitlines() if s.startswith("{")]
        assert report["exit_code"]==0 and sha(output/"results.sqlite3")==report["database_sha256"]
        return report
    old = ["make","--no-print-directory","-f",str(original/"tools/Makefile")]
    # HERE in the original Makefile is derived from MAKEFILE_LIST.
    default = ["make","--no-print-directory"]
    checkpoint = scratch/"old checkpoint"
    for file in ("prime_slab_cpu.py","prime_slabs/cpu.py","prime_slabs/certify.py","prime_slabs/cpu_store.py"):
        assert sha(original/"tools/scripts/agent"/file)==sha(experiments/"tools/scripts/agent"/file)
    seed = pilot("old-seed",old,original/"tools",checkpoint,32)
    assert seed["result"]["boxes_processed"]==32 and seed["result"]["reason"]=="batch-box-limit"
    old_boxes,old_nodes,old_ids=state(checkpoint)
    assert len(old_boxes)==32 and old_nodes
    result = {}
    for stage,cmd in [("legacy",old),("selected",default),("rollback",old),("restored",default)]:
        cwd=original/"tools" if cmd==old else host
        folder=scratch/stage
        shutil.copytree(checkpoint,folder)
        mixed=pilot(stage+"-continue",cmd,cwd,folder,64)
        assert mixed["result"]["boxes_skipped"]==32 and mixed["result"]["boxes_processed"]==32
        assert mixed["pilot"]["boxes_complete"]==64 and mixed["pilot"]["raw_slots"]==1600
        boxes,nodes,ids=state(folder)
        assert old_boxes.items()<=boxes.items() and old_nodes.items()<=nodes.items() and old_ids.items()<=ids.items()
        resumed=pilot(stage+"-resume",cmd,cwd,folder,64)
        assert resumed["result"]["boxes_skipped"]==64 and resumed["result"]["boxes_processed"]==0
        assert resumed["measurement"]["evaluation_ns"]==0 and resumed["pilot"]==mixed["pilot"]
        assert state(folder)[:2]==(boxes,nodes)
        norm=hashlib.sha256()
        for key,body in sorted(boxes.items()):
            norm.update(json.dumps([key,json.loads(body)],sort_keys=True).encode())
        for key,body in sorted(nodes.items()):
            node=json.loads(body)
            for tier in node["tiers"]:
                del tier["producer"],tier["evaluation_ns"]
            norm.update(json.dumps([key,node],sort_keys=True).encode())
        result[stage]=dict(scientific=norm.hexdigest(),old_boxes=len(old_boxes),old_nodes=len(old_nodes),
                           boxes=len(boxes),nodes=len(nodes),slots=mixed["pilot"]["raw_slots"],
                           skipped_boxes=resumed["result"]["boxes_skipped"],resume_ns=resumed["measurement"]["evaluation_ns"])
    assert len({row["scientific"] for row in result.values()})==1
    for target in ["prime-slab-cpu-test","prime-slab-cpu-mutation-test"]:
        run(target,default+[target],host)
    assert "Ran 20 tests" in (evidence/"prime-slab-cpu-test.stderr").read_text()
    assert '"mutation_exit":1' in (evidence/"prime-slab-cpu-mutation-test.stdout").read_text()
    (evidence/"accepted.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,sort_keys=True))
