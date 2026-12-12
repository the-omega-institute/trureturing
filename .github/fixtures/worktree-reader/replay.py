"""Compare deployed CLI behavior with the host Make callback and the disk component."""
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tarfile
import tempfile

area=Path(__file__).resolve().parent
inputs=Path("host").resolve()
tools=Path("tools").resolve()
member=sys.argv[1]
receipt=Path(sys.argv[2])
plan=json.loads((area/"archives.json").read_text())[member]

def command(*args,cwd=None,check=True,extra=None):
    p=sp.run(args,cwd=cwd or host,env=env|(extra or {}),capture_output=True,text=True,timeout=1200)
    if check and p.returncode:
        raise AssertionError((args,p.returncode,p.stdout[-2800:],p.stderr[-2800:]))
    return p

def run(*args,cwd=None):
    return command(*args,cwd=cwd).stdout.strip()

def pending(got):
    messages=[x for x in got.stderr.splitlines() if x.startswith("WORKTREE_AGENT_PENDING ")]
    assert len(messages)==1,(messages,got.stderr[-1200:])
    return json.loads(messages[0].split(" ",1)[1])

def rows(got,kind):
    return [obj for line in got.stdout.splitlines() if line.startswith("{") if (obj:=json.loads(line)).get("event")==kind]

with tempfile.TemporaryDirectory(dir=receipt.parent) as tmp:
    root=Path(tmp).resolve()
    host=root/"host"
    host.mkdir()
    env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root),MISE_ACTIVATE_AGGRESSIVE="1",
             WORKTREE_AGENT_ID="codex:reader",MSBUILDDISABLENODEREUSE="1",UseSharedCompilation="false",DOTNET_CLI_USE_MSBUILD_SERVER="0")
    assert run("git","rev-parse","HEAD",cwd=tools)==plan["head"]
    run(sys.executable,"package_release.py",cwd=tools)
    archive=tools/"build/trureturing-tools.tar.gz"
    assert sha256(gzip.decompress(archive.read_bytes())).hexdigest()==plan["tar_sha256"]
    print("Verified release contents",member,flush=True)
    historical=Path("historical").resolve()
    assert run("git","rev-parse","HEAD",cwd=historical)=="51e34aff59795b8d6ca451f8a4843ae47024b287"
    prior=json.loads((historical/"Meta/tools-release.json").read_bytes())
    assert prior["source_sha"]=="d4834b4c517858e165e874b903c678119360a0e4"
    previous=root/"old-release.tar.gz"
    with previous.open("wb") as dst:
        sp.run(["gh","api","--allow-escape-sequences","-H","Accept: application/octet-stream","repos/the-omega-institute/trureturing-tools/releases/assets/869134232"],stdout=dst,check=True)
    assert sha256(previous.read_bytes()).hexdigest()==prior["sha256"]
    run(sys.executable,"-I","-B",".github/scripts/install-tools.py","--archive",previous,"--archive-only",cwd=historical)
    assert (historical/"tools/.release-sha256").read_text().strip()==prior["sha256"]
    print("Installed historical archive",prior["version"],flush=True)
    for name in ("Directory.Build.props","Directory.Packages.props","global.json","lean-toolchain","lake-manifest.json","Makefile",".chrono-harness/worktree.json"):
        dest=host/name
        dest.parent.mkdir(exist_ok=True,parents=True)
        shutil.copy2(inputs/name,dest)
    profile="Meta/worktree-pending/legacy" if member=="468" else "Meta/worktree-allocator/disk"
    shutil.copytree(inputs/profile,host/profile)
    (host/"tools").mkdir()
    fixture=host/"fixture.csproj"
    fixture.write_text('<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework><EnableDefaultCompileItems>false</EnableDefaultCompileItems></PropertyGroup></Project>')
    run("dotnet","new","sln","--name","StrataLint","--format","sln","--output",host/"tools")
    run("dotnet","sln",host/"tools/StrataLint.sln","add",fixture)
    run("dotnet","restore","--use-lock-file",fixture)
    run("git","init","-qb","dev")
    run("git","add","-f","--","Directory.Build.props","Directory.Packages.props","global.json","Makefile","lean-toolchain","lake-manifest.json","fixture.csproj","packages.lock.json","tools/StrataLint.sln","Meta",".chrono-harness/worktree.json")
    run("git","-c","user.name=Fixture","-c","user.email=fixture@localhost","commit","-qm","Original downstream")
    base=run("git","rev-parse","HEAD")
    with tarfile.open(archive) as package:
        package.extractall(host,filter="data")
    if member=="468":
        reference=command("make","--no-print-directory","worktree-pending","WORKTREE_PROTOCOL=legacy")
        assert json.loads(reference.stdout)["complete"]
    newtree=root/"trureturing-allocated"
    shell=["/bin/bash",host/"tools/scripts/worktree-init.sh","governance","allocated",newtree,base,"1"]
    created=command(*shell)
    startup,=rows(created,"worktree_init")
    assert startup["status"]=="succeeded" and startup["dotnet_restore"]=="restored",startup
    assert run("git","rev-parse","HEAD",cwd=newtree)==base
    assert run("git","branch","--show-current",cwd=newtree)=="lane/governance/allocated"
    assert (newtree/"obj/project.assets.json").is_file()
    dll,=(host/"tools/StrataLint.Cli/bin/Release").glob("*/StrataLint.dll")
    cli=["dotnet",dll,"worktree"]
    result=dict(member=member,plan=plan,assembly=sha256(dll.read_bytes()).hexdigest(),startup=startup)
    result["historical_archive"]=prior
    if (area/"worktree.json").is_file():
        provider=json.loads((area/"worktree.json").read_text())
        binary=Path(run("mise","-C",host/profile,"exec","http:chrono-worktree","--","/usr/bin/which","chrono-worktree"))
        checksum=sha256(binary.read_bytes()).hexdigest()
        assert checksum in provider["assets"].values()
        result.update(issuer=provider["source"],binary=checksum)
    print("Created a registered checkout using the packaged CLI",member,flush=True)
    if member=="468":
        assert pending(created)["pending"]==1
        actual=command(*cli,"pending")
        ref=command("make","--no-print-directory","worktree-pending","WORKTREE_PROTOCOL=legacy")
        assert json.loads(actual.stdout)==json.loads(ref.stdout) and pending(actual)==pending(ref)
        assert json.loads(actual.stdout)["pending"][0]["path"]==str(newtree)
        location=host/profile
        saved=location.rename(root/"saved-pending")
        location.mkdir()
        broken=command(*cli,"pending")
        assert "missing Worktree pending profile" in broken.stderr and not json.loads(broken.stdout)["complete"]
        before=run("git","worktree","list","--porcelain")
        error=command(*cli,"--kind","governance","--name","bad-base","--path",root/"bad-base","--base","absent-reader-commit","--skip-restore",check=False)
        assert error.returncode!=0 and "missing Worktree pending profile" in error.stderr,error
        location.rmdir()
        unavailable=command(*cli,"pending")
        assert "missing Worktree pending profile" in unavailable.stderr and not json.loads(unavailable.stdout)["complete"]
        legacy=command(sys.executable,"-B",historical/"tools/scripts/worktree/worktree_protocol.py","--source",host,"pending")
        assert json.loads(legacy.stdout)==json.loads(ref.stdout)
        saved.rename(location)
        restored=command(*cli,"pending")
        assert json.loads(restored.stdout)==json.loads(ref.stdout) and pending(restored)==pending(ref)
        assert before==run("git","worktree","list","--porcelain")
        result.update(pending=pending(restored),withdrawn=error.returncode,restored=True,historical=True)
    else:
        assert b"WorktreeProtocol.worktree_host_cleanup.py" not in dll.read_bytes()
        a,b=rows(created,"worktree_disk")
        assert [a["path"],b["path"]]==[str(host),str(newtree)]
        assert b["measured_path"]==str(root) and b["available_bytes"]>0
        original=command(sys.executable,"-B",historical/"tools/scripts/host-cleanup.py","check-disk",
                         "--path",host,"--path",root/"other fresh","--allow-low-disk",cwd=historical)
        x,y=rows(original,"worktree_disk")
        assert [x["measured_path"],y["measured_path"]]==[a["measured_path"],b["measured_path"]]
        assert [x["total_bytes"],y["total_bytes"]]==[a["total_bytes"],b["total_bytes"]]
        result["historical_disk"]=[x,y]
        pin=host/profile/"mise.toml"
        original=pin.read_bytes()
        pin.write_bytes((area/"rollback.toml").read_bytes())
        def deferred():
            return command(*cli,"--kind","governance","--name","deferred","--path",root/"deferred","--base",base,"--skip-restore",
                          extra={"WORKTREE_REQUIRE_DISK_CHECK":"1"},check=False)
        fail=deferred()
        assert fail.returncode==2 and "E_WORKTREE: usage: chrono-worktree" in fail.stderr and not (root/"deferred").exists(),fail
        pin.unlink()
        absent=deferred()
        assert absent.returncode==1 and "missing disk profile" in absent.stderr and not (root/"deferred").exists(),absent
        pin.write_bytes(original)
        restored=command("/bin/bash",host/"tools/scripts/worktree-init.sh","governance","deferred",root/"deferred",base,"0",extra={"WORKTREE_REUSE_ANY":"1"})
        assert not rows(restored,"worktree_disk")
        assert restored.returncode==0 and (root/"deferred").exists(),restored
        assert run("git","rev-parse","HEAD",cwd=root/"deferred")==base
        result.update(disk=[a,b],withdrawn=fail.returncode,missing=absent.returncode,restored=True)
    receipt.write_text(json.dumps(result,indent=2)+"\n")
    print("Restoration passed",member,flush=True)
