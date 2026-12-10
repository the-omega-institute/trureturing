"""Replay the Lake reader on a compiled author module through each released calling convention."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

fx=Path(__file__).resolve().parent
def child(label, folder, work, trace, art):
    sys.path.insert(0,str(folder))
    import lean_module_shards as reader
    bad=work/"bad.trace"
    request=dict(files=[str(art)],traces=[str(trace)],localTraces=[str(trace),str(bad)])
    invalid=request|dict(traces=[str(bad)])
    if hasattr(reader,"read_artifact_hashes"):
        direct=lambda req:reader.read_artifact_hashes(work,req)
    else:
        def direct(req):
            result=subprocess.run(["lean","--run",str(folder/"ModuleArtifactHashes.lean")],input=json.dumps(req),cwd=work,capture_output=True,text=True)
            if result.returncode:raise ValueError(result.stderr)
            return result.stdout.splitlines()
    values=direct(request)
    assert len(values)==3 and values[1:]==["valid","invalid"]
    try:direct(invalid)
    except ValueError as e:assert str(e)
    else:raise AssertionError("invalid required trace passed")
    stream=hasattr(reader,"artifact_hash_reader")
    if stream:
        with reader.artifact_hash_reader(work) as read:
            assert read(request)==values
            try:read(invalid)
            except ValueError as e:assert str(e)
            else:raise AssertionError("stream accepted the corrupt required trace")
            assert read(request)==values
    print(json.dumps(dict(values=values,stream=stream,required_rejected=True)))


def main():
    spec=json.loads((fx/"registration.json").read_bytes())
    inputs=json.loads((fx/"research-subjects.json").read_bytes())
    host=Path.cwd()
    root=Path(os.environ["GITHUB_WORKSPACE"])
    original=root/"math19348"
    subject=inputs["75"]["subjects"]["19348"]
    assert subprocess.check_output(["git","-C",original,"rev-parse","HEAD"],text=True).strip()==subject["head"]
    out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
    proof=json.loads((out/"research/receipt.json").read_bytes())
    assert proof["tree"]==spec["selected_tree"] and set(proof["readers"]["75"]["cases"])=={"19348","19625"}
    assert not (host/"tools").exists() and not (host/"Meta/tools-release.json").exists()
    with TemporaryDirectory(dir=out) as scratch:
        tmp=Path(scratch)
        profile=host/"Meta/actions-shard-restore"
        env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(root),"PYTHONDONTWRITEBYTECODE":"1","MISE_QUIET":"1"}
        run=["mise","-q","-C",str(profile)]
        subprocess.run(run+["install","http:trureturing-compiler-cache"],env=env,check=True)
        binary=Path(subprocess.check_output(run+["which","--tool","http:trureturing-compiler-cache","trureturing-compiler-cache"],env=env,text=True).strip())
        package=binary.parent.parent
        payload=package/"lib/lake-seed"
        issued=(payload/"current-issuer").read_text().strip()
        platform="macos-aarch64" if sys.platform=="darwin" else "linux-aarch64"
        members=json.loads((fx/"lean-members.json").read_bytes())[platform]
        assert members["current"]==issued
        for path,digest in members["members"].items():
            assert hashlib.sha256((package/Path(path).relative_to("trureturing-compiler-cache")).read_bytes()).hexdigest()==digest
        old=tmp/"historical";old.mkdir()
        # Use the exact historical wrapper with the published dependency closure, whose imports are unchanged.
        location=payload/issued/"tools/scripts/worktree"
        for f in location.iterdir():
            if f.name not in ("ModuleArtifactHashes.lean","lean_module_shards.py"):
                (old/f.name).symlink_to(f)
        for key in ("ModuleArtifactHashes.lean","lean_module_shards.py"):
            (old/key).write_bytes((fx/("archived-"+key)).read_bytes())
        stem=Path(*subject["module"].split("."))
        trace=original/".lake/build/lib/lean"/stem.with_suffix(".trace")
        art=trace.with_suffix(".olean")
        assert trace.is_file() and art.is_file(),(trace,art)
        work=tmp/"work";work.mkdir()
        (work/"lean-toolchain").write_bytes((original/"lean-toolchain").read_bytes())
        damage=json.loads(trace.read_bytes())|{"depHash":"0123456789abcdef"}
        (work/"bad.trace").write_text(json.dumps(damage))
        labels={"archived":old,"selected":location,"prior":payload/"2357651bf339ec2e691a62f4a8dc8445a09276d4/tools/scripts/worktree"}
        observed={}
        for label,folder in labels.items():
            observed[label]=json.loads(subprocess.check_output([sys.executable,"-B",__file__,label,folder,work,trace,art],env=env))
        assert observed["archived"]==observed["selected"]
        assert observed["selected"]["stream"] and observed["prior"]["values"]==observed["selected"]["values"]
        evidence=dict(tree=spec["selected_tree"],readers=observed,artifact=hashlib.sha256(art.read_bytes()).hexdigest(),trace=hashlib.sha256(trace.read_bytes()).hexdigest())
        (out/"lean-readers.json").write_text(json.dumps(evidence,indent=2)+"\n")
if __name__=="__main__":
    if len(sys.argv)>1:child(sys.argv[1],*[Path(p) for p in sys.argv[2:]])
    else:main()
