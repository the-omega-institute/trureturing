"""Build the packaged CLI without the historical embedded module and create a real checkout."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile


def verify(root, inputs, candidate, profiles, policy, pin=None, installer=None):
    def run(*args, cwd=None, **kw):
        return subprocess.check_output(args, cwd=cwd or host, text=True, **kw)
    host = root / "allocator"
    host.mkdir()
    for name in ("Directory.Build.props", "Directory.Packages.props", "global.json", "lean-toolchain","lake-manifest.json"):
        shutil.copy2(inputs / name, host / name)
    for name, body in profiles.items():
        dest = host / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(body)
    config = host / ".chrono-harness/worktree.json"
    config.parent.mkdir()
    config.write_bytes(policy)
    (host / "tools").mkdir()
    fixture = host / "fixture.csproj"
    fixture.write_text('<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><TargetFramework>net10.0</TargetFramework><EnableDefaultCompileItems>false</EnableDefaultCompileItems></PropertyGroup></Project>')
    run("dotnet","new","sln","--name","StrataLint","--format","sln","--output",host/"tools")
    run("dotnet","sln",host/"tools/StrataLint.sln","add",fixture)
    run("dotnet","restore","--use-lock-file",fixture)
    run("git","init","-qb","dev")
    run("git","add","--","Directory.Build.props","Directory.Packages.props","global.json",
        "lean-toolchain","lake-manifest.json","fixture.csproj","packages.lock.json",
        "tools/StrataLint.sln","Meta",".chrono-harness/worktree.json")
    run("git","-c","user.name=Fixture","-c","user.email=fixture@invalid","commit","-qm","Small locked downstream")
    downstream_base = run("git", "rev-parse", "HEAD").strip()
    if pin:
        # The legacy downstream revision restores a tracked solution. Today’s host installs
        # the Tools release into a directory the host itself no longer tracks.
        run("git", "rm", "tools/StrataLint.sln")
        manifest = host / "Meta/tools-release.json"
        manifest.write_text(json.dumps(pin,indent=2)+"\n")
        path = host / ".github/scripts/install-tools.py"
        path.parent.mkdir(parents=True)
        shutil.copy2(installer,path)
        run("git", "add", "--", "Meta/tools-release.json", ".github/scripts/install-tools.py")
        run("git", "-c", "user.name=Fixture", "-c", "user.email=fixture@invalid",
            "commit", "-qm", "Select the released Tools archive on the host")
        assert not run("git", "ls-files", "--", "tools").strip()
        run(sys.executable,"-I","-B",path,"--archive",candidate,"--archive-only")
        assert (host/"tools/.release-sha256").read_text().strip() == pin["sha256"]
    else:
        with tarfile.open(candidate) as package:
            package.extractall(host,filter="data")
    module = host / "tools/scripts/worktree/worktree_maintenance.py"
    module.unlink()
    dest = root / "trureturing-lease-replay"
    # Use the allocator's supported low-disk override during this test checkout.
    env=os.environ | dict(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root),
                         MSBUILDDISABLENODEREUSE="1",DOTNET_CLI_USE_MSBUILD_SERVER="0",
                         UseSharedCompilation="false",WORKTREE_AGENT_ID="codex:lease-replay")
    program=["/bin/bash",host/"tools/scripts/worktree-init.sh","governance","lease-replay",dest,downstream_base,"1"]
    got=subprocess.run(program,cwd=root,env=env,capture_output=True,text=True,timeout=1800)
    assert got.returncode==0,(got.returncode,got.stdout[-2000:],got.stderr[-2000:])
    report,=[row for line in got.stdout.splitlines() if line.startswith("{")
             if (row:=json.loads(line)).get("event")=="worktree_init"]
    assert report["status"]=="succeeded" and report["path"]==str(dest) and report["dotnet_restore"]=="restored",report
    assert run("git","rev-parse","--abbrev-ref","HEAD",cwd=dest).strip()=="lane/governance/lease-replay"
    assert run("git","rev-parse","HEAD",cwd=dest).strip()==downstream_base
    assert (dest/"obj/project.assets.json").is_file()
    assert (dest/"packages.lock.json").read_bytes()==(host/"packages.lock.json").read_bytes()
    dll,=(host/"tools/StrataLint.Cli/bin/Release").glob("*/StrataLint.dll")
    blob=dll.read_bytes()
    assert b"WorktreeProtocol.worktree_protocol.py" in blob and b"WorktreeProtocol.worktree_maintenance.py" not in blob
    return dict(status=report["status"],dotnet_restore=report["dotnet_restore"],assembly_sha256=hashlib.sha256(blob).hexdigest(),
                legacy_module=module.exists(),base_revision=report.get("base_revision"),branch=report.get("branch"))
