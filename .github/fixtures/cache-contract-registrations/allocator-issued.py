"""Exercise the public legacy allocation route with two real registrations of the same branch."""
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import shutil
from tempfile import TemporaryDirectory

area = Path(__file__).resolve().parent
def git(folder, *args):
    return subprocess.check_output(["git", "-C", folder, *map(str, args)], text=True).strip()

def run(db, tree, out, phase, expected, archive=None):
    def obj(*args):
        return subprocess.check_output(["git", "--git-dir", db, *args])
    paths = ["Makefile", ".github/scripts/install-tools.py", ".chrono-harness/worktree.json",
             "Meta/worktree-allocator", "Meta/worktree-pending", "Meta/worktree-notify",
             ".config/mise/conf.d", ".gitignore", "Directory.Build.props", "Directory.Packages.props",
             "lean-toolchain", "global.json", "Reg/lakefile.toml", "Reg/lake-manifest.json", "lake-manifest.json"]
    if archive is not None:
        paths.append("Meta/tools-release.json")
    files = obj("ls-tree", "-r", "--name-only", tree, *paths).decode().splitlines()
    with TemporaryDirectory(dir=out) as tmp:
        folder = Path(tmp)
        host = folder / "host"
        host.mkdir()
        for name in files:
            file = host / name
            file.parent.mkdir(parents=True, exist_ok=True)
            file.write_bytes(obj("show", tree+":"+name))
        git(host, "init", "-qb", "dev")
        git(host, "add", "-f", ".")
        git(host, "-c", "user.name=Fixture", "-c", "user.email=fixture@localhost", "commit", "-qm", "Worktree inputs")
        git(host, "update-ref", "refs/remotes/origin/dev", "HEAD")
        name = "duplicate-registration"
        branch = "lane/governance/"+name
        owner = "codex:"+name
        first = folder/("trureturing-"+name)
        git(host, "worktree", "add", "-qb", branch, first, "HEAD")
        second = folder / "second-registration"
        git(host, "worktree", "add", "-q", "--force", second, branch)
        for path in (first,second):
            admin = Path(git(path, "rev-parse", "--absolute-git-dir"))
            ident = dict(version=1,registration=[admin.stat().st_dev,admin.stat().st_ino],creator=owner,
                         allocation=dict(agent=owner,branch="refs/heads/"+branch))
            (admin/"agent-state.json").write_text(json.dumps(ident))
            (path/"untracked-contributor.txt").write_text(path.name)
        def snapshot():
            return dict(worktrees=git(host,"worktree","list","--porcelain"), refs=git(host,"show-ref"),
                        markers=[(p/"untracked-contributor.txt").read_text() for p in (first,second)],
                        state=[(Path(git(p,"rev-parse","--absolute-git-dir"))/"agent-state.json").read_text() for p in (first,second)])
        before = snapshot()
        if archive is not None:
            pin = json.loads((host/"Meta/tools-release.json").read_bytes())
            assert sha256(archive.read_bytes()).hexdigest()==pin["sha256"]
            cache=host/"build/tools-releases"
            cache.mkdir(parents=True)
            shutil.copyfile(archive,cache/(pin["sha256"]+".tar.gz"))
        bin_dir=folder/"bin"
        bin_dir.mkdir()
        (bin_dir/"python3").symlink_to(sys.executable)
        env=dict(os.environ,PATH=str(bin_dir)+os.pathsep+os.environ["PATH"],MISE_TRUSTED_CONFIG_PATHS=str(host),
                 WORKTREE_AGENT_ID=owner,DOTNET_NOLOGO="1",MISE_CEILING_PATHS=str(folder))
        config=host/".config/mise/conf.d"
        tool="http:trureturing-interface-inventory"
        reg_env=dict(env,MISE_OVERRIDE_CONFIG_FILENAMES="reg-interface.toml",MISE_CEILING_PATHS=str(config.parent))
        mise=["mise","-C",str(config)]
        subprocess.run([*mise,"install",tool],cwd=host,env=reg_env,check=True)
        verifier=Path(subprocess.check_output([*mise,"which","trureturing-reg-manifest","--tool",tool],
                                               cwd=host,env=reg_env,text=True).strip())
        assert verifier.is_absolute() and verifier.is_file()
        env.update(PATH=str(verifier.parent)+os.pathsep+env["PATH"],TRURETURING_REG_MANIFEST=str(verifier))
        args=["make","--no-print-directory","worktree","WORKTREE_ALLOCATOR=legacy","KIND=governance",
              "NAME="+name,"BASE=HEAD","ALLOW_LOW_DISK=1"]
        p=subprocess.run(args,cwd=host,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=2100)
        for key,body in (("stdout",p.stdout),("stderr",p.stderr)):
            (out/(phase+"."+key)).write_bytes(body)
        after = snapshot()
        invariants={key:before[key]==after[key] for key in before}
        queue=sorted(x.name for x in (host/".git/worktree-maintenance/requests").glob("*"))
        print(phase, p.returncode, p.stderr.decode(errors="replace")[-1900:],flush=True)
        invoked_archive = (host/"tools/.release-sha256").is_file()
        if expected == "missing":
            assert p.returncode == 2 and not queue and all(invariants.values())
            assert b"Meta/tools-release.json" in p.stderr and b"install-tools" in p.stderr
        else:
            assert p.returncode == 0 and len(queue) == 1, (phase, p.stderr[-2400:])
            assert all(invariants[k] for k in ("worktrees","refs","markers"))
            assert [json.loads(r) for r in before["state"]] == [json.loads(r) for r in after["state"]]
            receipt, = [r for line in p.stdout.splitlines() if line.startswith(b"{")
                        if (r := json.loads(line)).get("event") == "worktree_init"]
            assert receipt["status"] == "reused" and Path(receipt["path"]) == second and not receipt["candidate_refusals"]
            if expected == "archive":
                assert sha256((host/"tools/scripts/worktree-init.sh").read_bytes()).hexdigest() == "3c0a1d47c180b93c767baa6ecfd3dd033d161ce8b39fdc94020050821bd80dc6"
                assert (host/"tools/.release-sha256").read_text().strip() == pin["sha256"]
        assert invoked_archive == (expected == "archive")
        (out/(phase+".registrations.json")).write_text(json.dumps(dict(before=before,after=after),indent=2))
        return dict(tree=tree,used_archive=invoked_archive,routes_sha256=sha256((host/"Meta/worktree-allocator/contributors.json").read_bytes()).hexdigest(),
                    command=args,exit=p.returncode,registrations=2,preserved=invariants,queued=len(queue),
                    stdout_sha256=sha256(p.stdout).hexdigest(),stderr_sha256=sha256(p.stderr).hexdigest())
