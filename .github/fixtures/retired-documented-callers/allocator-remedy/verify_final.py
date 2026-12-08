"""Replay the cold host command and verify its original transcripts independently."""
import argparse
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import re
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
import urllib.parse
import zipfile

HERE = Path(__file__).resolve().parent
PROFILE = "Meta/host-clean-all/mise.toml"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
CONFIG = ".chrono-harness/worktree.json"
LOCK = "Meta/tools-release.json"
WITHDRAWN = "ad422953532bee1bf9dda98a57188b9a7b72fd9c"
ARTIFACT_WITHDRAWN = {'tag': 'host-cleanup-v0.1.0-alpha.1.pr.267', 'files': {'linux-x86_64': {'asset': 'trureturing-host-cleanup-linux-x86_64.tar.gz', 'sha256': 'cf47ebe8fe04ff95011c4799ac80aedc5587a9628e15bb034ed3ebbbd9d0f9e5', 'binary_sha256': '1a0174692ca2a0578b69a0f457622181a52aaf894bc7d082b8891db734321e8c'}, 'linux-aarch64': {'asset': 'trureturing-host-cleanup-linux-aarch64.tar.gz', 'sha256': '46eff72cdff057d8db4229c0ea48518b005f5d9ade994b7eaff1bdcdacfc3ef1', 'binary_sha256': '6cc0671f2c1706b9148c6434f101bfb37b70f068efa1e30569823e75bc88d43c'}, 'macos-aarch64': {'asset': 'trureturing-host-cleanup-macos-aarch64.tar.gz', 'sha256': 'c375de1cb3f7e56c066dd51757d47e4f564de879581b15eb7d1bf337c0fc67c6', 'binary_sha256': 'c7b33544f6e7b1ee25f043f9f4039f40070a7cd85ab698527e670ae4d4026ec1'}}}
LANES = ("selected", "withdrawn", "artifact-withdrawn", "restored")
GROUP = "codex/sessions/2026/01/completed"
GROUP_FILES = ("rollout-a.jsonl", "rollout-b.jsonl")
CASES = ("invalid", "preview", "execute", "repeat")
BASE = "literal label with spaces"
REMOVE = {
    "codex/log/expired.log": "codex",
    "sshx/"+"a"*24: "sshx",
    "selected temp/expired": "tmp",
    "host-recoverable": "worktree_remnant",
    "host-with-unique-blueprint/.lake/build": "worktree_remnant_cache",
    "host/.lake/.release-extraction": "lean_staging",
    GROUP: "codex",
    "codex/sessions/2026/01/mixed/rollout-old.jsonl":"codex",
}
PRESERVE = {
    "outside/sentinel": b"outside\n",
    "selected temp/recent": b"recent\n",
    "selected temp/held": b"held\n",
    "selected temp/external-link": b"outside\n",
    "old-dirty/Blueprint/claim.md": b"uncommitted proof\n",
    "host-with-unique-blueprint/Blueprint/claim.md": b"unique proof\n",
    "host-held-cache/.lake/build/payload": b"guarded\n",
    "host/.lake/.release-backup-safe/build/data": b"backup\n",
    "host/.lake/.release-recent/build/data": b"recent staging\n",
    "codex/sessions/2026/01/mixed/keep.txt":b"unknown rollout sibling\n",
}
REGISTERED = ("host", "old-clean", "old-dirty", "old-locked")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True)+"\n")


def load(path):
    return json.loads(path.read_bytes())


def git_output(root, *args):
    return subprocess.check_output(["git", "-C", root, *args])


def git_text(root, *args):
    return git_output(root, *args).decode().strip()


def replaced_profile(selected):
    data = tomllib.loads(selected.decode())["tools"]
    worktree = data["cargo:chrono-harness/chrono-harness-worktree"]
    assert worktree["crate"] == worktree["bin"] == "chrono-worktree"
    assert worktree["locked"] in ("true", True)
    current = worktree["version"].removeprefix("rev:")
    assert re.fullmatch(r"[0-9a-f]{40}",current) and current != WITHDRAWN
    needle = ('version = "rev:'+current+'"').encode()
    assert selected.count(needle) == 1
    changed = selected.replace(needle, ('version = "rev:'+WITHDRAWN+'"').encode())
    before, after = tomllib.loads(selected.decode()), tomllib.loads(changed.decode())
    after["tools"]["cargo:chrono-harness/chrono-harness-worktree"]["version"] = "rev:"+current
    assert before == after
    return changed


def artifact_rollback(selected):
    data=tomllib.loads(selected.decode())
    old=ARTIFACT_WITHDRAWN
    key="http:trureturing-host-cleanup"
    current=data["tools"][key]
    version=current["version"]
    prior=old["tag"].split("-v",1)[1]
    assert version != prior
    raw=selected.replace(('version = "'+version+'"').encode(),('version = "'+prior+'"').encode())
    for slug,platform_name in (("linux-x64","linux-x86_64"),("linux-arm64","linux-aarch64"),("macos-arm64","macos-aarch64")):
        entry=current["platforms"][slug]
        known=old["files"][platform_name]
        assert raw.count(entry["url"].encode())==1 and raw.count(entry["checksum"].encode())==1
        url="https://github.com/the-omega-institute/trureturing-tools/releases/download/"+old["tag"]+"/"+known["asset"]
        raw=raw.replace(entry["url"].encode(),url.encode()).replace(entry["checksum"].encode(),("sha256:"+known["sha256"]).encode())
    after=tomllib.loads(raw.decode())
    assert after["tools"][key]!=current
    after["tools"][key]=current
    assert after==data
    return raw


def phase_profile(selected,phase):
    if phase=="artifact-withdrawn": return artifact_rollback(selected)
    if phase=="withdrawn": return replaced_profile(selected)
    return selected


def protection_state(root):
    values = {}
    for name in PRESERVE:
        p = root/name
        values[name] = {
            "sha256": digest(p.read_bytes()) if p.is_file() else None,
            "link": os.readlink(p) if p.is_symlink() else None,
        }
    return values


def repository_state(root):
    repo = root/"host"
    refs = git_text(repo, "for-each-ref", "--format=%(refname) %(objectname)").splitlines()
    rows = git_output(repo, "worktree", "list", "--porcelain", "-z").split(b"\0\0")
    registrations = {}
    for row in rows:
        if not row: continue
        fields = [item.decode() for item in row.split(b"\0") if item]
        path = Path(fields[0].removeprefix("worktree "))
        assert path.parent == root
        registrations[path.name] = fields[1:]
    return {
        "protected": protection_state(root),
        "artifacts": {name: (root/name).exists() for name in REMOVE},
        "refs": refs, "registrations": registrations,
        "group_members":{name:(root/GROUP/name).exists() for name in GROUP_FILES},
        "cold": not any((repo/p).exists() for p in ("tools", LOCK, "build/tools-releases", "trureturing-tools.tar.gz")),
    }


def make_args(case):
    command = ["make", "clean-all"]
    if case == "invalid":
        command.append("FORCE=2")
    if case in ("execute", "repeat"):
        command.append("FORCE=1")
    command.extend(["BASE="+BASE, "CLEAN_MIN_AGE_HOURS=24", "VERBOSE=1"])
    return command


def follow(root, selected, phase, output, subject, revision):
    repo = root/"host"
    repo.mkdir()
    (root/".metadata_never_index").touch()
    profile = phase_profile(selected,phase)
    git_text(repo,"init","-q")
    git_text(repo,"config","user.name","Cleanup fixture")
    git_text(repo,"config","user.email","fixture@invalid")
    git_text(repo,"config","gc.auto","0")
    original_objects=Path(git_text(subject,"rev-parse","--path-format=absolute","--git-path","objects")).resolve(strict=True)
    # Each disposable clone owns its registration database, refs, index and
    # worktree bytes. The candidate object database is borrowed read-only.
    (repo/".git/objects/info/alternates").write_text(str(original_objects)+"\n")
    # The source object store can stop at a shallow boundary. A clone borrowing
    # its objects must share that ancestry boundary for real git rev-list calls.
    shallow=Path(git_text(subject,"rev-parse","--path-format=absolute","--git-path","shallow"))
    if shallow.is_file():
        boundary=shallow.read_bytes()
        assert boundary and all(re.fullmatch(rb"[0-9a-f]{40}",line) for line in boundary.splitlines())
        (repo/".git/shallow").write_bytes(boundary)
    git_text(repo,"sparse-checkout","set","--no-cone","/Makefile","/"+CONFIG,"/"+PROFILE,"/Meta/worktree-allocator/admission/mise.toml","/Meta/worktree-allocator/admission/source/mise.toml","/Blueprint/claim.md","/.gitignore")
    git_text(repo,"symbolic-ref","HEAD","refs/heads/fixture-main")
    git_text(repo,"update-ref","refs/heads/fixture-main",revision)
    git_text(repo,"reset","--hard",revision)
    assert git_text(repo,"rev-parse","HEAD")==revision
    for name in ("Makefile",CONFIG,PROFILE):
        assert (repo/name).read_bytes()==(output.parent/"inputs"/name).read_bytes()
    # During staged adoption only the aggregate lock is withdrawn. The final
    # retired candidate already omits it, so its original SHA remains the HEAD.
    lock_state=subprocess.run(["git","-C",repo,"cat-file","-e",revision+":"+LOCK],capture_output=True)
    changes=[]
    if lock_state.returncode==0:
        git_text(repo,"update-index","--force-remove","--",LOCK)
        changes.append(LOCK)
    if profile!=selected:
        (repo/PROFILE).write_bytes(profile)
        git_text(repo,"add","--",PROFILE)
        changes.append(PROFILE)
    if changes:
        actual=git_text(repo,"diff","--cached","--name-only","HEAD").splitlines()
        assert sorted(actual)==sorted(changes)
        git_text(repo,"commit","-qm","Exercise explicit component selection and aggregate withdrawal")
    subject_head=git_text(repo,"rev-parse","HEAD")
    assert sorted(git_text(repo,"diff",revision,subject_head,"--name-only").splitlines())==sorted(changes)
    assert not (repo/"tools").exists() and not (repo/LOCK).exists()
    git_text(repo,"update-ref","refs/remotes/origin/dev","HEAD")
    # The old linked trees get a real recoverable path/blob while the principal
    # host stays on the exact candidate and keeps the original business data.
    def input_git(args, body, env=None):
        return subprocess.check_output(["git","-C",repo,*args],input=body,env=env).decode().strip()
    blob=input_git(["hash-object","-w","--stdin"],b"recoverable proof\n")
    blueprint=input_git(["mktree"],("100644 blob "+blob+"\tclaim.md\n").encode())
    config_blob=git_text(repo,"rev-parse","HEAD:"+CONFIG)
    config_tree=input_git(["mktree"],("100644 blob "+config_blob+"\tworktree.json\n").encode())
    fixture_tree=input_git(["mktree"],("040000 tree "+config_tree+"\t.chrono-harness\n040000 tree "+blueprint+"\tBlueprint\n").encode())
    old_env=os.environ|{"GIT_AUTHOR_DATE":"2001-01-01T00:00:00Z","GIT_COMMITTER_DATE":"2001-01-01T00:00:00Z"}
    oid=input_git(["commit-tree",fixture_tree,"-m","Expired fixture registration"],b"",old_env)
    for name in REGISTERED[1:]:
        git_text(repo,"worktree","add","-q","-b",name,root/name,oid)
    git_text(repo,"worktree","lock","--reason","fixture lease",root/"old-locked")
    def write(name,data):
        p=root/name
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(data)
    for name,data in PRESERVE.items():
        if name.endswith("/external-link"):
            (root/name).symlink_to(root/"outside/sentinel")
        else:
            write(name,data)
    for name in list(REMOVE)[:3]:
        write(name,b"expired artifact\n")
    write("host-recoverable/Blueprint/claim.md",b"recoverable proof\n")
    write("host-recoverable/.lake/build/example.olean",b"generated")
    write("host-with-unique-blueprint/.lake/build/example.olean",b"generated")
    write("host/.lake/.release-extraction/build/example.olean",b"staging")
    for name in GROUP_FILES:
        write(GROUP+"/"+name,b"expired rollout")
    write("codex/sessions/2026/01/mixed/rollout-old.jsonl",b"old rollout")
    old=time.time()-3*86400
    for name in [*REMOVE,"host-with-unique-blueprint","host-held-cache","selected temp/held","host/.lake/.release-backup-safe"]:
        p=root/name
        paths=sorted(p.rglob("*"),key=lambda child:len(child.parts),reverse=True) if p.is_dir() else []
        for item in [*paths,p]:
            os.utime(item,(old,old),follow_symlinks=False)
    runtime=root/"runtime"
    runtime.mkdir()
    env=os.environ|{"CLEAN_CODEX_HOME":str(root/"codex"),"CLEAN_SSHX_HOME":str(root/"sshx"),
                    "CLEAN_TMP_ROOT":str(root/"selected temp"),"TMPDIR":str(runtime),
                    "MISE_DATA_DIR":str(root.parent/"mise-data"),"MISE_CACHE_DIR":str(root.parent/"mise-cache"),
                    "MISE_TRUSTED_CONFIG_PATHS":str(repo),"MISE_CEILING_PATHS":str(root)}
    for key in ["CLEAN_CODEX_HOME","CLEAN_SSHX_HOME","CLEAN_TMP_ROOT","TMPDIR"]:
        assert Path(env[key]).is_relative_to(root)
    (output/"profile.toml").write_bytes(profile)
    save(output/"before.json",repository_state(root))
    cache=Path.home()/".cache/stratalint-lean-cache-guards"
    cache.mkdir(parents=True,exist_ok=True)
    address=digest(str((root/"host-held-cache/.lake").resolve()).encode())
    with (root/"selected temp/held").open("rb") as active, (cache/(address+".lock")).open("ab") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        from verify_remedy import admission
        reported = admission(repo,output,env)
        for case in CASES:
            cmd=make_args(case)
            if case in ('execute','repeat'):
                assert cmd[:len(reported)] == reported
                cmd = [*reported, *cmd[len(reported):]]
            with (output/(case+".stdout")).open("wb") as out, (output/(case+".stderr")).open("wb") as err:
                completed=subprocess.run(cmd,cwd=repo,env=env,stdout=out,stderr=err)
            save(output/(case+".json"),{"command":cmd,"exit":completed.returncode,"state":repository_state(root)})
    programs={}
    for name in ("chrono-worktree","trureturing-host-cleanup"):
        probe=subprocess.run(["mise","--quiet","-C",str(repo/Path(PROFILE).parent),"which",name],cwd=repo,env=env,capture_output=True,check=True)
        (output/(name+".which")).write_bytes(probe.stdout)
        exe=Path(probe.stdout.decode().strip()).resolve(strict=True)
        assert exe.is_relative_to(Path(env["MISE_DATA_DIR"]).resolve())
        programs[name]=digest(exe.read_bytes())
    return {"fixture":str(root),"profile_sha256":digest(profile),"programs":programs,"fixture_head":subject_head,"withdrawn_paths":sorted(changes)}


def verify_evidence(payload, output):
    output = Path(output)
    assert re.fullmatch(r"[0-9a-f]{40}",payload["revision"])
    assert set(payload["phases"]) == set(LANES)
    assert set(payload["inputs"]) == {"Makefile",CONFIG,PROFILE}
    for path,sha in payload["inputs"].items():
        assert digest((output/"inputs"/path).read_bytes()) == sha
    selected = (output/"inputs"/PROFILE).read_bytes()
    results = {}
    for phase in LANES:
        folder=output/phase
        p=payload["phases"][phase]
        observed=folder.joinpath("profile.toml").read_bytes()
        assert observed==phase_profile(selected,phase) and digest(observed)==p["profile_sha256"]
        assert re.fullmatch("[a-f0-9]{40}",p["fixture_head"])
        expected_changes = [LOCK] if payload["source_lock"] else []
        if phase in ("withdrawn","artifact-withdrawn"):
            expected_changes.append(PROFILE)
        assert sorted(expected_changes)==p["withdrawn_paths"]
        if not expected_changes:
            assert p["fixture_head"]==payload["revision"]
        root=Path(p["fixture"])
        for tool,sha in p["programs"].items():
            assert re.fullmatch("[a-f0-9]{64}",sha)
            where=Path((folder/(tool+".which")).read_text().strip())
            assert where.is_absolute() and where.is_relative_to(root.parent/"mise-data")
        assert set(p["programs"])=={"chrono-worktree","trureturing-host-cleanup"}
        assert root.is_absolute() and root.name.startswith(".host-clean-all-") and root.name.endswith(".noindex")
        baseline=load(folder/"before.json")
        expected_protected={k:{"sha256":digest(content),"link":str(root/"outside/sentinel") if k.endswith("/external-link") else None} for k,content in PRESERVE.items()}
        assert baseline["protected"]==expected_protected and baseline["cold"] is True
        assert baseline["artifacts"]==dict.fromkeys(REMOVE,True) and baseline["group_members"]==dict.fromkeys(GROUP_FILES,True)
        assert set(baseline["registrations"])==set(REGISTERED)
        assert "locked fixture lease" in baseline["registrations"]["old-locked"]
        assert len(baseline["refs"])==5 and all(re.fullmatch(r"refs/[^ ]+ [0-9a-f]{40}",r) for r in baseline["refs"])
        results[phase]={}
        for case in CASES:
            report=load(folder/(case+".json"))
            stdout=(folder/(case+".stdout")).read_bytes()
            stderr=(folder/(case+".stderr")).read_bytes()
            code=report["exit"]
            expected=2 if case=="invalid" or (phase=="withdrawn" and case=="preview") else 0
            assert report["command"]==make_args(case) and code==expected,(phase,case,code,expected)
            state=report["state"]
            assert state["cold"] is True and state["protected"]==expected_protected and state["refs"]==baseline["refs"]
            expected_artifacts=dict.fromkeys(REMOVE,case in ("invalid","preview"))
            if phase=="artifact-withdrawn":expected_artifacts[GROUP]=True
            assert state["artifacts"]==expected_artifacts
            assert state["group_members"]==dict.fromkeys(GROUP_FILES,case in ("invalid","preview"))
            expected_regs=dict(baseline["registrations"])
            if case in ("execute","repeat"): del expected_regs["old-clean"]
            assert state["registrations"]==expected_regs
            if case=="invalid":
                assert b"FORCE must be 0 or 1" in stderr
            else:
                events=[json.loads(line) for line in stdout.splitlines() if line.startswith(b"{")]
                summary,=[r for r in events if r.get("event")=="host_cleanup_summary"]
                assert summary["mode"]==("dry_run" if case=="preview" else "delete")
                assert (summary["worktree_exit"]==0)==(expected==0)
                assert summary["status"]==("succeeded" if expected==0 else "failed")
                lanes=[r for r in events if r.get("event")=="clean_lanes_summary"]
                if expected==0:
                    lane,=lanes
                    assert lane["scope"]=="lanes_only" and lane["base_revision"]==BASE
                    assert lane["mode"]==("dry_run" if case=="preview" else "force")
                else:
                    assert b"preview-expired" in stdout+stderr or b"E_WORKTREE" in stderr
                items={r["path"]:r for r in events if r.get("event")=="host_cleanup_item"}
                removals=dict(REMOVE)
                if phase=="artifact-withdrawn":
                    del removals[GROUP]
                    removals.update({GROUP+"/"+name:"codex" for name in GROUP_FILES})
                for name,kind in removals.items():
                    key=str(root/name)
                    if case=="repeat":
                        assert key not in items
                    else:
                        assert items[key]["action"]==("would_remove" if case=="preview" else "removed") and items[key]["category"]==kind,(phase,case,key)
                registered_items={r["path"]:r for r in events if r.get("event")=="clean_lanes_item"}
                if expected==0 and case in ("preview","execute"):
                    assert registered_items[str(root/"old-clean")]["action"]==("would_remove" if case=="preview" else "removed")
            results[phase][case] = {"exit":code,"stdout_sha256":digest(stdout),"stderr_sha256":digest(stderr)}
    programs={k:v["programs"] for k,v in payload["phases"].items()}
    base=programs["selected"]
    assert programs["restored"]==base
    assert programs["withdrawn"]["trureturing-host-cleanup"]==base["trureturing-host-cleanup"]
    assert programs["withdrawn"]["chrono-worktree"]!=base["chrono-worktree"]
    prior=programs["artifact-withdrawn"]
    assert prior["chrono-worktree"]==base["chrono-worktree"] and prior["trureturing-host-cleanup"]!=base["trureturing-host-cleanup"]
    platform_name="macos-aarch64" if payload["system"]=="Darwin" else ("linux-aarch64" if payload["arch"]=="aarch64" else "linux-x86_64")
    assert prior["trureturing-host-cleanup"]==ARTIFACT_WITHDRAWN["files"][platform_name]["binary_sha256"]
    return results


def _exercise(root, output, subject, revision):
    selected=(output/"inputs"/PROFILE).read_bytes()
    phases={}
    for phase in LANES:
        destination=output/phase
        destination.mkdir()
        with tempfile.TemporaryDirectory(prefix=".host-clean-all-",suffix=".noindex",dir=root) as temp:
            phases[phase]=follow(Path(temp).resolve(),selected,phase,destination,subject,revision)
    return phases


def qualify_checkout(worktree, *, output):
    return qualify_host(worktree, output=output, require_retired=True)


def qualify_host(worktree, *, output, require_retired=False):
    if os.environ.get("GITHUB_ACTIONS")!="true" or os.environ.get("RUNNER_ENVIRONMENT")!="github-hosted":
        raise RuntimeError("cold cleanup qualification needs an ephemeral GitHub-hosted runner")
    runner=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    checkout=Path(worktree).resolve(strict=True)
    output=Path(output).resolve()
    output.mkdir(parents=True,exist_ok=True)
    revision=git_text(checkout,"rev-parse","HEAD")
    assert git_text(checkout,"status","--porcelain","--untracked-files=no")==""
    if require_retired:
        assert not (checkout/LOCK).exists() and not (checkout/"tools").exists()
    inputs={}
    for name in ("Makefile",CONFIG,PROFILE):
        raw=git_output(checkout,"show",revision+":"+name)
        assert raw==(checkout/name).read_bytes()
        target=output/"inputs"/name
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(raw)
        inputs[name]=digest(raw)
    with tempfile.TemporaryDirectory(prefix=".clean-verification-",suffix=".noindex",dir=runner) as temporary:
        root=Path(temporary).resolve()
        assert root.parent==runner
        if sys.platform=="linux":
            # proc is private to this disposable fixture. Remain the runner user inside the namespace.
            command=["sudo","unshare","--mount","--pid","--fork","--mount-proc","--",
                     "setpriv","--reuid",str(os.getuid()),"--regid",str(os.getgid()),"--init-groups","--",
                     "env","PATH="+os.environ["PATH"],"HOME="+str(Path.home()),"RUNNER_TEMP="+str(runner),
                     "GITHUB_ACTIONS=true","RUNNER_ENVIRONMENT=github-hosted",sys.executable,
                     str(Path(__file__).resolve()),"--fixture-root",str(root),"--output",str(output),"--source",str(checkout),"--revision",revision]
            subprocess.run(command,check=True)
            phases=load(output/"phases.json")
        else:
            assert sys.platform=="darwin"
            phases=_exercise(root,output,checkout,revision)
    payload={"revision":revision,"system":platform.system(),"arch":platform.machine(),"phases":phases,"inputs":inputs,"source_lock":bool(git_output(checkout,"ls-tree",revision,"--",LOCK))}
    verify_evidence(payload,output)
    return payload


def host_api(path):
    raw=subprocess.check_output(["gh","api","repos/the-omega-institute/trureturing/"+path])
    return json.loads(raw)


def verify_issued_program(pin, payload, root, runner):
    selected=tomllib.loads((root/"inputs"/PROFILE).read_text())["tools"]
    artifact_owner=pin["artifacts"]
    worktree=pin["worktree"]
    assert selected["cargo:chrono-harness/chrono-harness-worktree"]["version"]=="rev:"+worktree["source"]
    for repository,release in (("the-omega-institute/trureturing-tools",artifact_owner),("chrono-harness/chrono-harness-worktree",worktree)):
        assert release["release"]=="https://github.com/"+repository+"/releases/tag/"+release["tag"]
        remote=subprocess.check_output(["git","ls-remote","--tags","https://github.com/"+repository+".git",
                                       "refs/tags/"+release["tag"],"refs/tags/"+release["tag"]+"^{}"],text=True)
        refs=dict((name,oid) for oid,name in (row.split() for row in remote.splitlines()))
        ordinary="refs/tags/"+release["tag"]
        assert refs.get(ordinary+"^{}",refs[ordinary])==release["source"]
    arch,slug=("macos-aarch64","macos-arm64") if runner=="macos-26" else ("linux-aarch64","linux-arm64")
    file=artifact_owner["files"][arch]
    component=selected["http:trureturing-host-cleanup"]
    assert component["version"]==artifact_owner["tag"].split("-v",1)[1]
    name="trureturing-host-cleanup-"+arch+".tar.gz"
    assert file["asset"]==name
    assert component["platforms"][slug]=={"url":"https://github.com/the-omega-institute/trureturing-tools/releases/download/"+artifact_owner["tag"]+"/"+name,"checksum":"sha256:"+file["sha256"]}
    package=subprocess.check_output(["gh","release","download",artifact_owner["tag"],"-R","the-omega-institute/trureturing-tools","--pattern",name,"--output","-"])
    assert digest(package)==file["sha256"]
    with tarfile.open(fileobj=io.BytesIO(package),mode="r:gz") as archive:
        member,=archive.getmembers()
        assert member.name=="trureturing-host-cleanup" and member.isfile() and member.mode & 0o111
        binary=digest(archive.extractfile(member).read())
    assert binary==file["binary_sha256"]==payload["phases"]["selected"]["programs"]["trureturing-host-cleanup"]


def verify_landing(lane, accepted, *, area=HERE, profile=PROFILE, verify=verify_evidence):
    pr=host_api("pulls/"+str(accepted["pr"]))
    assert pr["merged"] and pr["merge_commit_sha"]==accepted["landing"]
    assert pr["base"]["ref"]==accepted["branch"] and pr["head"]["sha"]==accepted["head"]
    def required(job, run, head):
        actual=host_api("actions/jobs/"+str(job["id"]))
        assert (actual["name"],actual["conclusion"],actual["run_id"],actual["head_sha"],actual["run_attempt"])==(
            "required","success",run,head,1)
        assert actual["html_url"]==job["html_url"]
    required(accepted["pr_required"],accepted["pr_run"],accepted["head"])
    pull_run=host_api("actions/runs/"+str(accepted["pr_run"])+"/attempts/1")
    assert (pull_run["event"],pull_run["head_sha"],pull_run["conclusion"])==("pull_request",accepted["head"],"success")
    query=urllib.parse.urlencode({"branch":accepted["branch"],"event":"push","head_sha":accepted["landing"],"per_page":100})
    pushes=host_api("actions/runs?"+query)
    assert pushes["total_count"]<=100
    runs=sorted((r for r in pushes["workflow_runs"] if r["name"]=="CI"),key=lambda r:(r["created_at"],r["id"]))
    earliest=accepted["push"][0]
    assert runs and runs[0]["id"]==earliest["id"]
    push=host_api("actions/runs/"+str(earliest["id"])+"/attempts/1")
    assert (push["head_sha"],push["head_branch"],push["event"],push["conclusion"])==(accepted["landing"],accepted["branch"],"push","success")
    required(earliest["required"],earliest["id"],accepted["landing"])
    qualification=accepted["qualification"]
    run=host_api("actions/runs/"+str(qualification["id"])+"/attempts/1")
    assert (run["head_sha"],run["event"],run["conclusion"])==(qualification["head"],"workflow_dispatch","success")
    for runner,item in accepted["jobs"].items():
        original=host_api("actions/jobs/"+item["job"].rsplit("/",1)[1])
        assert (original["run_id"],original["head_sha"],original["run_attempt"],original["conclusion"],original["html_url"])==(
            run["id"],run["head_sha"],1,"success",item["job"])
        assert runner in original["name"]
        asset=host_api("actions/artifacts/"+str(item["artifact"]))
        assert asset["digest"]==item["digest"] and asset["workflow_run"]["id"]==run["id"] and asset["workflow_run"]["head_sha"]==run["head_sha"]
        archive=area/lane/(runner+".zip")
        assert "sha256:"+digest(archive.read_bytes())==asset["digest"]
        with tempfile.TemporaryDirectory() as directory,zipfile.ZipFile(archive) as z:
            target=Path(directory)
            for member in z.infolist():
                name=Path(member.filename)
                assert not name.is_absolute() and ".." not in name.parts and not stat.S_ISLNK(member.external_attr>>16)
            z.extractall(target)
            payload=load(target/"result.json")
            assert payload["revision"]==accepted["head"]
            assert payload["inputs"][profile]==accepted["pin"]["profile_sha256"]
            assert (payload["system"],payload["arch"])==(("Darwin","arm64") if runner=="macos-26" else ("Linux","aarch64"))
            verify(payload,target)
            if profile==PROFILE: verify_issued_program(accepted["pin"],payload,target,runner)


def verify_selection(git, show, base, row):
    ordinary=load(HERE/"ordinary/accepted.json")
    fixed=load(HERE/"fixed/accepted.json")
    assert ordinary["branch"]==row["branch"]=="dev"
    assert (row["landing"],row["head"])==(ordinary["landing"],ordinary["head"])
    for name,lane in (("fixed",fixed),("ordinary",ordinary)):
        verify_landing(name,lane)
        assert lane["pr_required"]["conclusion"]=="success"
        assert lane["push"] and all(check["run_attempt"]==1 and check["required"]["conclusion"]=="success" for check in lane["push"])
        for job in lane["jobs"].values():
            assert job["conclusion"]=="success" and re.fullmatch(r"sha256:[0-9a-f]{64}",job["digest"])
        assert set(lane["jobs"])=={"ubuntu-24.04-arm","macos-26"}
    pin=ordinary["pin"]
    selected={}
    for ref in (ordinary["landing"],base):
        raw=show(ref,PROFILE)
        assert digest(raw)==pin["profile_sha256"]
        replaced_profile(raw)
        make=show(ref,"Makefile").decode()
        assert re.search(r"^clean-all:\s*\n",make,re.M) and "trureturing-host-cleanup" in make
        doc=show(ref,SPEC).decode()
        assert "磁盘可用空间低于 5%" in doc and "`make clean-all FORCE=1`" in doc
        assert "`make -C tools clean-all FORCE=1`" not in doc
        selected[ref]={name:git("rev-parse",ref+":"+name) for name in ("Makefile",CONFIG,PROFILE,SPEC)}
    return {"command":"make clean-all FORCE=1","preview":"make clean-all","profile":pin["profile_sha256"],
            "fixed":fixed["landing"],"jobs":ordinary["jobs"],"selected":selected}


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--fixture-root",type=Path,required=True)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--source",type=Path,required=True)
    parser.add_argument("--revision",required=True)
    cli=parser.parse_args()
    assert re.fullmatch("[a-f0-9]{40}",cli.revision) and git_text(cli.source,"rev-parse","HEAD")==cli.revision
    assert os.environ.get("GITHUB_ACTIONS")=="true" and os.environ.get("RUNNER_ENVIRONMENT")=="github-hosted"
    assert cli.fixture_root.resolve().parent==Path(os.environ["RUNNER_TEMP"]).resolve()
    save(cli.output/"phases.json",_exercise(cli.fixture_root,cli.output,cli.source,cli.revision))
