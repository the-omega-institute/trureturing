from pathlib import Path
import os,sys,json,gzip,subprocess,tempfile
from hashlib import sha256
fx=Path(__file__).resolve().parent
spec=json.loads((fx/"registration.json").read_bytes())
host=Path.cwd();exp=host.parent/"trureturing-experiments"
assert subprocess.check_output(["git","rev-parse","HEAD^{tree}"],text=True).strip()==spec["selected_tree"]
assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
assert subprocess.check_output(["git","-C",exp,"rev-parse","HEAD"],text=True).strip()==spec["experiment"]
shader=exp/"tools/scripts/agent/prime_slabs/search.metal"
digest=lambda b:sha256(b).hexdigest()
source=shader.read_bytes()
assert digest(source)=="1305d0a1c9afd3d986f0d435ec3e8205d916ae951ff84420183e7ba1861b3e9d"
paper=json.loads((fx/"slab-paper.json").read_bytes())
archived_identity=paper["identity"]
rows=gzip.decompress(bytes.fromhex((fx/"slab-window.hex").read_text()))
assert digest(rows)==spec["raw"]
evidence=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations/kernel"
evidence.mkdir(exist_ok=True)
result={}
with tempfile.TemporaryDirectory() as d:
 probe = subprocess.run(["make", "--no-print-directory", "-C", str(exp/"tools"), "prime-slab-verify",
                         "SLAB_FIRST=148800", "SLAB_LAST=148863",
                         "SLAB_STATE="+str(Path(d)/"identity"), "SLAB_INPUT="+str(fx/"slab-input.json")],
                        capture_output=True, timeout=1800)
 (evidence/"identity-probe.stdout").write_bytes(probe.stdout)
 (evidence/"identity-probe.stderr").write_bytes(probe.stderr)
 assert probe.returncode == 0, probe.stderr[-2000:]
 brief, = [json.loads(line) for line in probe.stdout.splitlines() if line.startswith(b'{"artifact"')]
 identity = json.loads(Path(brief["artifact"]).read_bytes())["identity"]
 for key in ("schema","dependencies","kernel_sha256","input_sha256","normalization","precisions","fallback"):
  assert identity[key] == archived_identity[key]
 assert archived_identity["files"].items() <= identity["files"].items()
 for path, expected in identity["files"].items():
  assert digest((exp/"tools/scripts/agent"/path).read_bytes()) == expected
 (evidence/"identity.json").write_text(json.dumps(identity,indent=2))
 state=Path(d)/"state";window=state/"window-148800-148863";window.mkdir(parents=True)
 cp=window/"checkpoint.json";seed=dict(schema=identity["schema"],identity=identity,first_box=148800,last_box=148863)
 cp.write_text(json.dumps(seed|{"chunks":[]}))
 (window/"raw-148800-148863.jsonl").write_bytes(json.dumps(seed|{"provenance":{"source":"historical GPU replay","raw_sha256":digest(rows)}}).encode()+b"\n"+rows)
 args=["SLAB_FIRST=148800","SLAB_LAST=148863","SLAB_STATE="+str(state),"SLAB_INPUT="+str(fx/"slab-input.json")]
 try:
  for phase in ["selected","withdrawn","restored"]:
   if phase=="withdrawn":shader.unlink()
   elif phase=="restored":shader.write_bytes(source)
   for target in ["search","verify"]:
    key=phase+"-"+target
    run=subprocess.run(["make","--no-print-directory","-C",str(exp/"tools"),"prime-slab-"+target,*args],capture_output=True,timeout=1800)
    (evidence/(key+".stdout")).write_bytes(run.stdout);(evidence/(key+".stderr")).write_bytes(run.stderr)
    if phase=="withdrawn":
     assert run.returncode!=0 and b"search.metal" in run.stderr,(key,run.returncode,run.stderr[-1600:])
     result[key]=dict(exit=run.returncode,shader_missing=True);continue
    assert run.returncode==0,(key,run.stderr[-1200:])
    brief=json.loads(next(l for l in run.stdout.splitlines() if l.startswith(b'{"artifact"')))
    actual=json.loads(Path(brief["artifact"]).read_bytes())
    assert actual["status"]=="certified_window" and actual["identity"]==identity and actual["new_gpu_raw_rows"]==0
    counts=actual["summary"]
    assert counts["by_outcome"]==dict(negative=456,inactive=1144)
    assert counts["raw_stream_sha256"]==spec["raw"] and counts["classification_stream_sha256"]==spec["classified"]
    if phase=="selected" and target=="search":assert actual["recovered_gpu_raw_rows"]==1600
    if target=="verify":assert actual["verification_replay_rows"]==1600
    result[key]=dict(exit=0,raw=counts["raw_stream_sha256"],classified=counts["classification_stream_sha256"],outcomes=counts["by_outcome"],kernel=actual["identity"]["kernel_sha256"])
   if phase=="selected":expected=digest(cp.read_bytes())
   assert digest(cp.read_bytes())==expected
 finally:shader.write_bytes(source)
assert not subprocess.check_output(["git","status","--porcelain"])
assert not subprocess.check_output(["git","-C",exp,"status","--porcelain"])
(evidence/"accepted.json").write_text(json.dumps(result,indent=2)+"\n")
