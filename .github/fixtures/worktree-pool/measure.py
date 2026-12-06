"""Compare both public pool locations with the historical installation and a component rollback."""
import hashlib
import fcntl
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile

import worktree_pool as pool


def refusal_controls(host, checkout, where, verifier, invoke, logs):
    target, name, who = checkout
    admin = Path(pool.git("rev-parse","--absolute-git-dir",cwd=target))
    record = admin / "agent-state.json"
    marker = target / "resume-contributor.txt"
    saved = record.read_bytes()
    dirty = marker.read_bytes()
    before = pool.common["queue"](host)
    results = {}
    def refuse(label, *, base="HEAD", requested=name):
        inventory = pool.git("worktree","list","--porcelain")
        refs = pool.git("for-each-ref","--format=%(refname) %(objectname)","refs/heads")
        identifier = where + "-control-" + label
        args = ["make", "--no-print-directory", "worktree", "WORKTREE_ALLOCATOR=legacy",
                "KIND=governance", "NAME="+requested, "BASE="+base, "WORKTREE_AGENT_ID="+who,
                "TRURETURING_REG_MANIFEST="+str(verifier)]
        call = invoke(identifier,args)
        assert call["exit"] == 2 and "Meta/tools-release.json" in (logs/(identifier+".log")).read_text()
        assert pool.common["queue"](host) == before and saved == record.read_bytes()
        assert pool.git("worktree","list","--porcelain") == inventory
        assert pool.git("for-each-ref","--format=%(refname) %(objectname)","refs/heads") == refs
        results[label] = dict(exit=2,queued=0)
    refuse("unclaimed",requested=name+"-absent")
    sibling = pool.git("-c","user.name=Fixture","-c","user.email=test@example.org","commit-tree",
                       pool.git("rev-parse","HEAD^{tree}"),"-p","HEAD","-m","Incompatible sibling")
    refuse("incompatible-base",base=sibling)
    lease = host/".git/worktree-initialization"/(hashlib.sha256(os.fsencode(target)).hexdigest()+".lock")
    with lease.open("a") as stream:
        fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB)
        refuse("busy")
    duplicate = host.parent/"duplicate registration"
    pool.git("worktree","add","-q","--force",duplicate,"lane/governance/"+name)
    try:
        refuse("duplicate")
    finally:
        pool.git("worktree","remove",duplicate)
    moved = host.parent/"temporarily unavailable contributor"
    target.rename(moved)
    try:
        refuse("unavailable")
    finally:
        moved.rename(target)
    assert marker.read_bytes()==dirty
    return results


def measure(selection, archive, output):
    source = Path.cwd().resolve()
    logs = output.parent / "pool-logs"
    logs.mkdir(exist_ok=True)
    with archive.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == selection["aggregate"]["sha256"]
    with tarfile.open(archive) as package:
        files = {p: package.extractfile(p).read() for p in selection["members"]}
        assert {p: hashlib.sha256(data).hexdigest() for p, data in files.items()} == selection["members"]
    rows = {"arch": platform.machine(), "system": platform.system(), "cases": {}, "controls": {}, "commands": {}, "refs": {}}
    def save():
        output.write_text(json.dumps(rows, indent=2) + "\n")
    def invoke(label, argv):
        assert not any(a.startswith("DEST=") for a in argv)
        log = logs / (label + ".log")
        with log.open("wb") as stream:
            process = subprocess.run(argv, stdout=stream, stderr=subprocess.STDOUT, timeout=1200)
        outcome = dict(argv=argv, exit=process.returncode, timed_out=False, log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
        rows["commands"][label] = outcome
        save()
        return outcome
    def fill(target, revision, paths):
        for name in paths:
            dest = target / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(subprocess.check_output(["git", "-C", source, "show", revision + ":" + name]))
    def clear(target):
        for path in ("tools", "build/tools-releases", "Meta/tools-release.json"):
            item = target / path
            if item.is_dir() and not item.is_symlink():
                shutil.rmtree(item)
            else:
                item.unlink(missing_ok=True)

    lock = "Meta/tools-release.json"
    with tempfile.TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP", str(logs))) as temp:
        scratch = Path(temp).resolve()
        bin_dir = scratch / "bin"
        bin_dir.mkdir()
        (bin_dir / "python3").symlink_to(sys.executable)
        os.environ.update(PATH=str(bin_dir) + os.pathsep + os.environ["PATH"], MISE_CEILING_PATHS=str(scratch),
                          MISE_TRUSTED_CONFIG_PATHS=str(scratch), DOTNET_NOLOGO="1", DOTNET_CLI_TELEMETRY_OPTOUT="1")
        env_dest = os.environ.pop("DEST", None)
        assert not env_dest
        for where in ("conventional", "relocated"):
            host = scratch / where / "host"
            host.mkdir(parents=True)
            fill(host, selection["base"], [*selection["common"], lock])
            os.chdir(host)
            git = pool.git
            git("init", "-qb", "dev")
            git("add", "-f", ".")
            git("-c", "user.name=Fixture", "-c", "user.email=test@example.com", "commit", "-qm", "Selected host entry")
            git("clone", "-q", "--bare", host, host.parent / "origin.git")
            git("remote", "add", "origin", host.parent / "origin.git")
            git("fetch", "-q", "origin")
            reg = pool.common["verifier"]()
            rows["cases"][where] = cases = {}
            with pool.registration(where) as checkout:
                target, name, who = checkout
                for mode in ("historical", "withdrawn", "head", "rollback", "restored", "ordinary"):
                    revision = selection[{"historical":"base", "withdrawn":"base", "ordinary":"head"}.get(mode, mode)]
                    rows["refs"][mode] = revision
                    clear(host)
                    clear(target)
                    if mode in ("historical", "ordinary"):
                        for item in (host, target):
                            fill(item, selection["base"], [lock])
                        cache = host / "build/tools-releases"
                        cache.mkdir(parents=True)
                        shutil.copyfile(archive, cache / (selection["aggregate"]["sha256"] + ".tar.gz"))
                    if mode != "historical" and mode != "withdrawn":
                        fill(host, revision, selection["delta"])
                    prefix = where + "-" + mode + "-"
                    if mode in ("withdrawn", "rollback"):
                        before = pool.common["queue"](host)
                        inventory = git("worktree", "list", "--porcelain")
                        admin = Path(git("rev-parse", "--absolute-git-dir", cwd=target))
                        record = (admin / "agent-state.json").read_bytes()
                        old = (target / "resume-contributor.txt").read_bytes()
                        results = {}
                        for state in ("empty", "corrupt"):
                            if state == "corrupt":
                                pool.damage(target, files)
                            args = ["make", "--no-print-directory", "worktree", "WORKTREE_ALLOCATOR=legacy",
                                    "KIND=governance", "NAME="+name, "BASE=HEAD", "WORKTREE_AGENT_ID="+who,
                                    "TRURETURING_REG_MANIFEST="+str(reg)]
                            call = invoke(prefix+state, args)
                            assert call["exit"] == 2 and (admin / "agent-state.json").read_bytes() == record
                            assert "Meta/tools-release.json" in (logs/(prefix+state+".log")).read_text()
                            assert pool.common["queue"](host) == before and git("worktree","list","--porcelain") == inventory
                            assert (target / "resume-contributor.txt").read_bytes() == old
                            if state == "corrupt":
                                assert (target/"tools/lean-inspector-reg/lake-manifest.json").read_bytes() == b'{"packages":[]}\n'
                            results[state] = {"exit": 2, "queued": 0}
                        cases[mode] = results
                    else:
                        empty = pool.public(invoke, logs, prefix+"empty", checkout, reg)
                        if mode == "ordinary":
                            assert (target/"tools/.release-sha256").read_text().strip() == selection["aggregate"]["sha256"]
                            assert not (host/"tools").exists()
                        if mode in ("head", "restored"):
                            pool.common["absent"](host)
                            pool.common["absent"](target)
                        # Exercise a previously materialized directory without a package-install stamp.
                        if (target/"tools").is_dir():
                            shutil.rmtree(target/"tools")
                        pool.damage(target, files)
                        repaired = pool.public(invoke, logs, prefix+"corrupt", checkout, reg)
                        pool.check_materialized(target, files)
                        assert repaired == empty
                        if mode != "historical":
                            assert empty == cases["historical"]["empty"] and not (host/"tools").exists()
                            assert not (target/"tools/.release-sha256").exists()
                        cases[mode] = {"empty": empty, "corrupt": repaired}
                    if mode == "head":
                        rows["controls"][where] = refusal_controls(host,checkout,where,reg,invoke,logs)
                    save()
            os.chdir(source)
    return rows


if __name__ == "__main__":
    measure(json.loads(Path(sys.argv[1]).read_bytes()), Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
