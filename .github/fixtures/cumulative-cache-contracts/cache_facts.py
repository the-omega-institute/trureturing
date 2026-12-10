"""Verify individual cache failure domains through the installed Make/xUnit entry."""
from pathlib import Path
from xml.etree import ElementTree as ET
import hashlib
import io
import json
import os
import subprocess
import sys
import tarfile
import tempfile

here=Path(__file__).resolve().parent;ordinary=here.parent;area=ordinary.parent;root=area.parent
sys.path.insert(0,str(ordinary))
def read(p):return json.loads(p.read_bytes())
def sha(raw):return hashlib.sha256(raw).hexdigest()
def check(call,base,cwd=None):
    return subprocess.check_output(["git","-C",call,*base],cwd=cwd)
def test(work,out,env,label,expected):
    dest=out/label;dest.mkdir()
    cmd=["make","-C","tools","test","TEST_PROJECT=tools/tests/StrataLint.Cache.Tests/StrataLint.Cache.Tests.csproj",
         "TEST_FILTER=FullyQualifiedName~StrataLint.Cache.Tests.LeanCachePublishTests"]
    with (dest/"make.log").open("wb") as log:
        result=subprocess.run(cmd,cwd=work,env=env|dict(TEST_RESULTS_DIRECTORY=str(dest)),stdout=log,stderr=subprocess.STDOUT)
    files=list(dest.rglob("*.trx"))
    assert len(files)==1,(label,result.returncode,(dest/"make.log").read_text()[-1200:])
    raw=files[0].read_bytes();records=ET.fromstring(raw).findall(".//{*}UnitTestResult")
    facts={r.attrib["testName"].split(".")[-1]:r.attrib["outcome"] for r in records}
    expected_facts={n:"Failed" if n==expected else "Passed" for n in names}
    failures=[r for r in records if r.attrib["outcome"]=="Failed"]
    assert facts==expected_facts and result.returncode==(2 if expected else 0),(label,facts,result.returncode,(dest/"make.log").read_text()[-1200:])
    return dict(argv=cmd,code=result.returncode,facts=facts,sha256=sha(raw),
                messages=[f.findtext("./{*}Output/{*}ErrorInfo/{*}Message",default="") for f in failures])
cases={
    "pr":("lean_pr_cache.py",'("repos/" + repository + "/" + path).rstrip("/")','"repos/" + repository + "/" + path',
          "PrPreparationActivatesOnlyForSourceHeadOrActualMerge"),
    "snapshot":("lean_actions.py",'"X-GitHub-Api-Version": "2022-11-28"','"X-GitHub-Api-Version": "2020-01-01"',
                "ActionsSeedsValidateRestoreAndSnapshotMaterial"),
    "partition":("lean_actions.py",'"release_prefix": f"lean-cache-v2-','"release_prefix": f"lean-cache-v3-',
                 "ActionsInputPartitionUsesPinnedGenerationAndElanKey")}
names={case[3] for case in cases.values()}
if __name__=="__main__":
    import deliver as d
    hostcase=root/"current-caller-inventory/configuration-42681-registrations-dev-candidate"
    base=read(hostcase/"binding.json")["base"]
    pinned=json.loads(check(hostcase/"host.git",["show",base+":Meta/tools-release.json"]))
    previous=ordinary/"preflight-ed450d15bf9d/previous.tar.gz";assert sha(previous.read_bytes())==pinned["sha256"]
    release=read(area/"release/receipt.json")
    selection=read(area/"retired.json")
    pair=read(ordinary/"f6b5f304bcb9a78d02173af7e24bdfb9b2d5d60f/public-archives.json")
    public=ordinary/"f6b5f304bcb9a78d02173af7e24bdfb9b2d5d60f/preview/trureturing-tools.tar.gz"
    assert sha(public.read_bytes())==pair["new"]["sha256"]
    history=read(area/"mutations.json")
    assert release["sha256"]==sha((area/"trureturing-cache-publish-contracts.tar.gz").read_bytes())
    workrun=Path(tempfile.mkdtemp(prefix="receipt-",dir=here)); rows={}; digests={}
    inputs=["global.json",".editorconfig","Directory.Build.props","Directory.Packages.props","lean-toolchain",
            "lake-manifest.json","lakefile.toml","Makefile","Meta",".github/workflows",".github/scripts",".config/mise"]
    hostdata=check(hostcase/"host.git",["archive",base,"--",*inputs])
    with tempfile.TemporaryDirectory(dir=here) as tmp:
        tmp=Path(tmp);work=tmp/"host";work.mkdir();bins=tmp/"bin";bins.mkdir();(bins/"python3").symlink_to(sys.executable)
        env=os.environ|dict(MISE_CEILING_PATHS=str(tmp),MISE_TRUSTED_CONFIG_PATHS=str(work),MISE_ACTIVATE_AGGRESSIVE="1",
             MISE_DATA_DIR=str(tmp/"data"),MISE_CACHE_DIR=str(tmp/"cache"),MISE_STATE_DIR=str(tmp/"state"),
             PATH=str(bins)+os.pathsep+os.environ["PATH"],PYTHONDONTWRITEBYTECODE="1")
        with tarfile.open(fileobj=io.BytesIO(hostdata)) as archive:archive.extractall(work,filter="data")
        with tarfile.open(previous) as archive:archive.extractall(work,filter="data")
        for mode in ("bundled","released"):
            if mode=="released":
                with tarfile.open(public) as archive:
                    assert not set(selection["moved"])&set(archive.getnames())
                    new=archive.extractfile(d.CALLER).read()
                old=(work/d.CALLER).read_bytes()
                with tarfile.open(root/"pair-after-230/219/trureturing-tools.tar.gz") as planned:
                    assert planned.extractfile(d.CALLER).read()==new
                (work/d.CALLER).write_bytes(new)
                for member in selection["moved"]:(work/member).unlink()
                profile=work/d.COMPONENT;profile.parent.mkdir(parents=True,exist_ok=True);profile.write_text(selection["pin"])
                assert release["asset"] in profile.read_text()
                digests.update(old=sha(old),new=sha(new))
            rows[mode]={}
            rows[mode]["healthy"]=test(work,workrun,env,mode+"-healthy",None)
            for case,(program,anchor,replacement,fact) in cases.items():
                file=work/"tools/scripts/worktree"/program;original=file.read_text()
                assert original.count(anchor)==1 and history[case]["installed_program"]==program
                try:
                    file.write_text(original.replace(anchor,replacement))
                    result=test(work,workrun,env,mode+"-"+case,fact)
                    assert all(name in "".join(result["messages"]) for name in set(history[case]["candidate"]["failed"])), (case,result["messages"])
                    rows[mode][case]=result
                finally:file.write_text(original)
            rows[mode]["restored"]=test(work,workrun,env,mode+"-restored",None)
            if mode=="released":
                binary=Path(subprocess.check_output(["mise","-C",str(profile.parent),"which","trureturing-cache-publish-contracts","--tool","http:trureturing-cache-publish-contracts"],cwd=work,env=env,text=True).strip())
                digests["selected_binary"]=sha(binary.read_bytes())
                with tarfile.open(area/"trureturing-cache-publish-contracts.tar.gz") as package:
                    assert digests["selected_binary"]==sha(package.extractfile("bin/trureturing-cache-publish-contracts").read())
    for key in rows["bundled"]:
        for field in ("code","facts"):assert rows["bundled"][key][field]==rows["released"][key][field]
    final=dict(host=base,old=pinned,release=release,public_source=pair["new"],caller=digests,output=workrun.name,rows=rows)
    (here/"qualified.json").write_text(json.dumps(final,indent=2)+"\n")
    print(workrun,base,release["sha256"],flush=True)
