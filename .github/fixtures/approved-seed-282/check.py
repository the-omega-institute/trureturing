"""Run the approved, non-indexed Release fetch through a pinned main Make checkout."""
import argparse
from contextlib import chdir,contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

HERE=Path(__file__).resolve().parent
PROOF=json.loads((HERE/"baseline.json").read_bytes())
ENTRY="lean-cache-from-github-without-mathlib"
PROFILE=".config/mise/conf.d/trureturing-compiler-cache.toml"
CACHE="Meta/ci-cache-paths.json"
REPORT="lean-report-inputs.json"
ARTIFACT=".lake/build/lib/lean/D5/A.olean"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def run(argv,cwd,**kwargs):
    return subprocess.run(argv,cwd=cwd,check=True,capture_output=True,**kwargs).stdout
def git(repo,*args,**kwargs):
    return run(["git","-C",repo,*args],None,**kwargs)
def save(path,data):
    part=path.with_suffix(".tmp")
    part.write_text(json.dumps(data,indent=2)+"\n")
    part.replace(path)
@contextmanager
def withdrawn(path):
    data=path.read_bytes()
    path.unlink()
    try:yield
    finally:path.write_bytes(data)
def checkout(root,name,rev,objects):
    where=root/name
    run(["git","init","-q",where],None)
    (where/".git/objects/info/alternates").write_text(str(objects)+"\n")
    git(where,"sparse-checkout","init","--no-cone")
    selected=["/Makefile","/.config/","/.gitignore","/lean-toolchain","/Meta/","/.github/scripts/install-tools.py"]
    git(where,"sparse-checkout","set","--no-cone","--stdin",input=("\n".join(selected)+"\n").encode())
    git(where,"checkout","--quiet","--detach",rev)
    assert git(where,"rev-parse","HEAD").decode().strip()==rev and not git(where,"status","--porcelain")
    return where
def record_fetch(host,target,suite,snapshot,runtime,out,name,producer=None):
    out.mkdir(exist_ok=True)
    git_log=out/(name+".transport.jsonl")
    git_log.unlink(missing_ok=True)
    argv=[shutil.which("make"),"-C",str(host),ENTRY,"LEAN_CACHE_MODE=production",
          "LEAN_CACHE_REPOSITORY="+str(target),"LEAN_CACHE_APPROVED_TAG="+snapshot.name,
          "LEAN_CACHE_APPROVED_PRODUCER="+(producer or suite.producer_commit),"LEAN_CACHE_INDEXED=0","REFRESH_STALE=1"]
    env=runtime|{"FAKE_GH_LOG":str(git_log)}
    plan=run(argv+["-n"],host,env=env)
    assert PROOF["command"].encode() in plan and b"install-tools" not in plan
    (out/(name+".make")).write_bytes(plan)
    data=subprocess.run(argv,cwd=host,env=env,capture_output=True)
    for ext in ("stdout","stderr"):(out/(name+"."+ext)).write_bytes(getattr(data,ext))
    records=[json.loads(line.removeprefix(b"LEAN_CACHE_FETCH ")) for line in data.stdout.splitlines() if line.startswith(b"LEAN_CACHE_FETCH ")]
    calls=[json.loads(line) for line in git_log.read_bytes().splitlines()] if git_log.exists() else []
    downloads=[v[v.index("--pattern")+1] for v in calls if v[:2]==["release","download"]]
    artifact=target/ARTIFACT
    return dict(exit=data.returncode,receipts=records,downloads=downloads,stdout=sha(data.stdout),stderr=sha(data.stderr),
         artifact=sha(artifact.read_bytes()) if artifact.is_file() else None)
def positive(row,suite,snapshot):
    one,=row["receipts"]
    assert row["exit"]==0 and (one["status"],one["producer_commit_sha"],one["resolved"])==("unpacked",suite.producer_commit,snapshot.name),row
    assert sorted(row["downloads"])==["lean-build.tgz","manifest.json"] and row["artifact"]==PROOF["observations"]["historical"]["artifact"]
def negative(row):
    assert row["exit"]==2 and not row["artifact"]
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("git","tools","contracts","output"):parser.add_argument("--"+key,type=Path,required=True)
    parser.add_argument("--candidate-profile",type=Path,help="Complete tested host profile including the existing chrono entry")
    parser.add_argument("--qualification-baseline",type=Path,help="Reuse a completed original run and only run the candidate sequence")
    parser.add_argument("--host-commit", help="Immutable main candidate with the adopted profile")
    cli=parser.parse_args()
    prior=None
    if cli.qualification_baseline:
        assert cli.candidate_profile
        source=cli.qualification_baseline.resolve()
        prior=json.loads(source.read_bytes())
        assert prior["binding"]==PROOF["binding"] and prior["package"]==PROOF["fixture_release_sha256"]
        assert prior["machine"]==platform.machine() and prior["candidate"] is None and len(prior["observations"])==12
        for name,row in prior["observations"].items():
            for ext in ("stdout","stderr"):assert sha((source.parent/(name+"."+ext)).read_bytes())==row[ext]
    assert platform.machine() in ("aarch64","arm64") and platform.system() in ("Linux","Darwin")
    b=PROOF["binding"]
    for path,key in ((cli.tools,PROOF["historical_tools"]["sha256"]),(cli.contracts,PROOF["fixture_release_sha256"])):
        assert sha(path.read_bytes())==key
    objects=Path(git(cli.git,"rev-parse","--path-format=absolute","--git-path","objects").decode().strip())
    out=cli.output.resolve()
    out.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=out) as name:
        root=Path(name)
        tempfile.tempdir=str(root)
        old=checkout(root,"historical",b["base"],objects)
        naked=checkout(root,"retirement",b["retired"],objects)
        assert not (naked/"tools").exists() and not (naked/"Meta/tools-release.json").exists()
        assert not (old/REPORT).exists() and not (naked/REPORT).exists()
        assert git(naked,"rev-parse","HEAD^{tree}").decode().strip()==b["tree"]
        adopted=checkout(root,"adopted",cli.host_commit,objects) if cli.host_commit else None
        if adopted:
            assert cli.candidate_profile and (adopted/PROFILE).read_bytes()==cli.candidate_profile.read_bytes()
            assert not (adopted/"tools").exists()
        config=naked/PROFILE
        original=config.read_bytes()
        assert (old/PROFILE).read_bytes()==original and (old/"Makefile").read_bytes()==(naked/"Makefile").read_bytes()
        run([sys.executable,"-I","-B",old/".github/scripts/install-tools.py","--archive",cli.tools.resolve()],old)
        with tarfile.open(cli.contracts) as arc:arc.extractall(root/"contracts",filter="data")
        sys.path.insert(0,str(root/"contracts/lib"))
        mise={k:os.environ[k] for k in os.environ if k.startswith("MISE_")}
        mise.update(MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join(map(str,[old,naked]+([adopted] if adopted else []))),MISE_CEILING_PATHS=str(root),MISE_ACTIVATE_AGGRESSIVE="1",
                    MISE_LOG_LEVEL="error",PYTHONDONTWRITEBYTECODE="1")
        with chdir(old):
            from lean_seed_contract import TransportTests
            case="test_local_make_publication_and_restore_use_current_protected_head"
            if prior is None:
                with withdrawn(old/CACHE):
                    incomplete=TransportTests(case)
                    try:
                        try:incomplete.setUp()
                        except FileNotFoundError as failure:assert Path(failure.filename)==old/CACHE
                        else:raise AssertionError("published fixture did not require the producer cache-path registration")
                    finally:incomplete.doCleanups()
            suite=TransportTests(case)
            try:
                suite.setUp()
                snapshot,_,_=suite.local_assets_fixture(False)
                assert (suite.root/CACHE).read_bytes()==(old/CACHE).read_bytes()
                assert not git(suite.root,"ls-files","--",CACHE)
                assert git(suite.root,"ls-files","--",REPORT).decode().strip()==REPORT
                expected=(suite.root/ARTIFACT).read_bytes()
                assert sha(expected)==PROOF["observations"]["historical"]["artifact"]
                env=suite.transport_environment(GITHUB_ACTIONS="false")|mise
                for key in ("LEAN_COMPILER_CACHE","LEAN_CACHE_PUBLISHER","TRURETURING_COMPILER_CACHE_COMPONENT","MAKEFLAGS","MFLAGS"):
                    env.pop(key,None)
                rows={}
                def fetch(label,host=old,target=suite.root):
                    shutil.rmtree(target/".lake/build",ignore_errors=True)
                    row=record_fetch(host,target,suite,snapshot,env,out,label)
                    rows[label]=row
                    save(out/"observed.json",rows)
                    return row
                if prior is None:
                    positive(fetch("historical"),suite,snapshot)
                    failure=fetch("retired",naked)
                    negative(failure)
                    assert not failure["downloads"] and b"lean-cache-publish.sh: No such file" in (out/"retired.stderr").read_bytes()
                    with withdrawn(old/CACHE):positive(fetch("caller-without-cache-paths"),suite,snapshot)
                    with withdrawn(suite.root/CACHE):
                        positive(fetch("target-without-cache-paths"),suite,snapshot)
                    with withdrawn(suite.root/REPORT):
                        missing=fetch("target-without-report")
                        negative(missing)
                        assert not missing["downloads"] and REPORT in str(missing["receipts"])
                    linked=root/"linked"
                    git(suite.root,"worktree","add","--quiet","--detach",linked,"HEAD")
                    assert (linked/".git").is_file() and not (linked/CACHE).exists() and (linked/REPORT).is_file()
                    linked_case=fetch("linked",target=linked)
                    negative(linked_case)
                    assert not linked_case["downloads"] and "linked worktree" in str(linked_case["receipts"]),linked_case
                    cloned=root/"standalone"
                    run(["git","clone","--quiet","--no-local",suite.root,cloned],root)
                    assert (cloned/".git").is_dir() and not (cloned/CACHE).exists() and (cloned/REPORT).is_file()
                    positive(fetch("standalone-without-cache-paths",target=cloned),suite,snapshot)
                    (cloned/CACHE).parent.mkdir(exist_ok=True)
                    (cloned/CACHE).write_bytes((old/CACHE).read_bytes())
                    (cloned/"Meta/FILEMAP.toml").write_bytes((suite.root/"Meta/FILEMAP.toml").read_bytes())
                    positive(fetch("standalone-with-registration",target=cloned),suite,snapshot)
                def preservation(host,prefix):
                    file=suite.root/ARTIFACT
                    for case,extra,producer in (("wrong-producer",{},("0"*40)),("interrupted-download",{"FAKE_FAIL_ASSET":"1"},None),
                                                ("damaged-fixture-payload",{},None)):
                        shutil.rmtree(suite.root/".lake/build",ignore_errors=True)
                        file.parent.mkdir(parents=True)
                        file.write_bytes(b"existing caller cache\n")
                        before=sha(file.read_bytes())
                        payload=snapshot/"lean-build.tgz"
                        pristine=payload.read_bytes()
                        try:
                            if case=="damaged-fixture-payload":
                                payload.write_bytes(bytes([pristine[0]^1])+pristine[1:])
                            item=record_fetch(host,suite.root,suite,snapshot,env|extra,out,prefix+"-"+case,producer)
                        finally:
                            if case=="damaged-fixture-payload":payload.write_bytes(pristine)
                        assert item["exit"]==2 and item["artifact"]==before and file.read_bytes()==b"existing caller cache\n",item
                        if case=="wrong-producer":
                            assert item["downloads"]==["manifest.json"] and "publication" in str(item["receipts"])
                        elif case=="interrupted-download":
                            assert item["downloads"]==["manifest.json","lean-build.tgz"]
                        if case=="damaged-fixture-payload":
                            assert item["downloads"] in (["manifest.json"],["manifest.json","lean-build.tgz"])
                            assert any(x in str(item["receipts"]).lower() for x in ("digest","sha256","checksum"))
                        rows[prefix+"-"+case]=item
                    save(out/"observed.json",rows)
                if prior is None:preservation(old,"historical")
                if cli.candidate_profile:
                    selected=cli.candidate_profile.read_bytes()
                    previous=tomllib.loads(original.decode())
                    updated=tomllib.loads(selected.decode())
                    key="http:trureturing-compiler-cache"
                    assert previous["tools"].pop(key)!=updated["tools"].pop(key) and previous==updated
                    try:
                        for label,data in (("selected",selected),("withdrawn",original),("restored",selected)):
                            config.write_bytes(data)
                            row=fetch(label,naked)
                            if label=="withdrawn":
                                negative(row)
                                assert not row["downloads"] and b"lean-cache-publish.sh: No such file" in (out/(label+".stderr")).read_bytes()
                            else:
                                positive(row,suite,snapshot)
                                preservation(naked,label)
                    finally:config.write_bytes(original)
                    if adopted:
                        for label,data in (("adopted",selected),("adopted-withdrawn",original),("adopted-restored",selected)):
                            (adopted/PROFILE).write_bytes(data)
                            row=fetch(label,adopted)
                            if label=="adopted-withdrawn":
                                negative(row)
                                assert not row["downloads"] and b"lean-cache-publish.sh: No such file" in (out/(label+".stderr")).read_bytes()
                            else:
                                positive(row,suite,snapshot)
                        assert not git(adopted,"status","--porcelain") and not (adopted/"tools").exists()
                if prior is None:positive(fetch("historical-restored"),suite,snapshot)
                assert not git(naked,"status","--porcelain") and not (naked/"tools").exists()
                save(out/"accepted.json",dict(host_commit=cli.host_commit,baseline_sha256=sha(cli.qualification_baseline.read_bytes()) if prior else None,platform=platform.platform(),machine=platform.machine(),binding=b,previous=sha(original),
                     candidate=sha(cli.candidate_profile.read_bytes()) if cli.candidate_profile else None,
                     package=PROOF["fixture_release_sha256"],target_report=sha((suite.root/REPORT).read_bytes()),
                     cache_paths=sha((suite.root/CACHE).read_bytes()),observations=rows))
            finally:suite.tearDown();suite.doCleanups()
if __name__=="__main__":main()
