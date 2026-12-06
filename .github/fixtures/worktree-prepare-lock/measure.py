"""Measure the released allocator and the selected host preparation from real Git worktrees."""
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile
import tomllib

selected = json.loads(os.environ["GUARD_REFS"])
sources = Path(os.environ["GITHUB_WORKSPACE"]) / "host"
paths = [
    ".gitignore", "Makefile", ".github/scripts/install-tools.py", "Meta/tools-release.json",
    "Meta/worktree-allocator/mise.toml", ".chrono-harness/worktree.json", "lean-toolchain",
    "lake-manifest.json", "global.json", "Directory.Build.props", "Directory.Packages.props",
    ".config/mise/conf.d/reg-workspace.toml", "Reg/lakefile.toml", "Reg/lake-manifest.json",
]
out = Path(os.environ["RUNNER_TEMP"]) / "worktree-preparation.json"
document = {"platform":platform.platform(),"arch":platform.machine(),"refs":selected,"cases":{}}
def git(root, *args):
    return subprocess.check_output(["git", *args],cwd=root)
def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream,"sha256").hexdigest()

for case, kind, locked, damaged in [
    ("historical-with-lock","before",True,False), ("adopted-with-lock","after",True,False),
    ("without-lock","after",False,False), ("rollback","before",False,False),
    ("restored","after",False,False), ("invalid-lock","after",True,True),
]:
    rev = selected[kind]
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as temp:
        root = Path(temp)/"main"
        dest = Path(temp)/"linked"
        root.mkdir()
        for path in paths:
            if not locked and path == "Meta/tools-release.json":
                continue
            product = root/path
            product.parent.mkdir(parents=True,exist_ok=True)
            product.write_bytes(git(sources,"show",rev+":"+path))
        pin_path = root/"Meta/tools-release.json"
        if damaged:
            pin=json.loads(pin_path.read_bytes())
            pin["sha256"]="invalid"
            pin_path.write_text(json.dumps(pin))
        git(root,"init","-qb","dev")
        git(root,"add",".")
        git(root,"-c","user.name=Fixture","-c","user.email=fixture@example.com","commit","-qm",case)
        remote=Path(temp)/"remote.git"
        git(root,"clone","-q","--bare",str(root),str(remote))
        git(root,"remote","add","origin",str(remote))
        env=os.environ | {"MISE_TRUSTED_CONFIG_PATHS":str(root.parent),"MISE_CEILING_PATHS":str(root.parent)}
        def call(cmd,cwd=root,check=False):
            return subprocess.run(cmd,cwd=cwd,env=env,check=check,text=True,capture_output=True,timeout=240)
        if locked and not damaged:
            pin=json.loads(pin_path.read_bytes())
            archive=Path(os.environ["RUNNER_TEMP"])/"trureturing-tools.tar.gz"
            if not archive.exists():
                call(["gh","release","download",pin["version"],"-R","the-omega-institute/trureturing-tools",
                      "-p",archive.name,"--dir",str(archive.parent)],check=True)
            assert digest(archive)==pin["sha256"]
            cache=root/"build/tools-releases"
            cache.mkdir(parents=True)
            shutil.copyfile(archive,cache/(pin["sha256"]+".tar.gz"))
        args=["make","--no-print-directory","worktree","KIND=governance","NAME=prepare-trial","BASE=HEAD",
              "DEST="+str(dest),"ALLOW_LOW_DISK=1"]
        proc=call(args)
        result=json.loads(proc.stdout)
        outputs=list(dest.glob("tools/**/obj/project.assets.json"))
        profile=tomllib.loads((root/"Meta/worktree-allocator/mise.toml").read_text())["tools"]["http:chrono-worktree"]
        exe=Path(call(["mise","-C","Meta/worktree-allocator","which","chrono-worktree","--tool","http:chrono-worktree"],check=True).stdout.strip())
        assert profile["platforms"]["linux-x64"]["checksum"]=="sha256:"+digest(exe)
        stamp=dest/"tools/.release-sha256"
        row={"argv":args,"source":rev,"config_digest":digest(root/".chrono-harness/worktree.json"),"binary":digest(exe),
             "make_exit":proc.returncode,"status":result.get("status"),"error":result.get("error"),
             "created":dest.exists(),"notification":result.get("maintenance"),"restore_count":len(outputs),
             "archive_stamp":stamp.read_text().strip() if stamp.exists() else None}
        document["cases"][case]=row
        out.write_text(json.dumps(document,indent=2)+"\n")
        if damaged:
            assert proc.returncode==2 and "invalid tools release pin" in row["error"] and not stamp.exists() and not outputs,row
        elif locked:
            assert proc.returncode==0 and outputs and row["archive_stamp"]==pin["sha256"],row
        else:
            for tree in (root,dest):
                assert all(not (tree/path).exists() for path in ("Meta/tools-release.json","tools","build/tools-releases"))
            assert row["created"] and proc.returncode==(2 if case=="rollback" else 0),row
            if case=="rollback":assert "host preparation dotnet failed" in row["error"],row
            else:assert row["notification"]["status"]=="unavailable",row
assert document["cases"]["historical-with-lock"]["restore_count"]==document["cases"]["adopted-with-lock"]["restore_count"]
