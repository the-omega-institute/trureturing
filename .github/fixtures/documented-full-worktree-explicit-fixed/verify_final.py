"""Qualify the public full-scope worktree command in a private Git inventory."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import platform
import re
import runpy
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
PROFILE = "Meta/clean-lanes/mise.toml"
CONFIG = ".chrono-harness/worktree.json"
SPEC = "docs/develop/spec/golden-ledger-repo-spec.md"
LOCK = "Meta/tools-release.json"
PROGRAM = "cargo:chrono-harness/chrono-harness-worktree"
PREVIOUS = "ad422953532bee1bf9dda98a57188b9a7b72fd9c"
FIXTURE_NAMES = ("old-clean", "old-dirty", "old-locked", "young")
CASES = {"preview": (), "other-force": ("FORCE=other", "BASE=display-only"),
         "force": ("FORCE=1",), "repeat": ("FORCE=1",)}
PREVIEW_CASES = {name: CASES[name] for name in ("preview", "other-force")}
PHASES = ("selected", "withdrawn", "restored")


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    path.write_text(json.dumps(value, indent=2)+"\n")


def git(repo, *args, data=None, env=None):
    return subprocess.check_output(["git", "-C", repo, *args], input=data, env=env)


def oid(repo, *args, **kwargs):
    return git(repo, *args, **kwargs).decode().strip()


def digest(raw):
    return sha256(raw).hexdigest()


def withdraw(selected):
    current = tomllib.loads(selected.decode())
    tool = current["tools"][PROGRAM]
    version = tool["version"]
    assert tool["bin"] == "chrono-worktree" and re.fullmatch("rev:[0-9a-f]{40}",version)
    assert version != "rev:"+PREVIOUS and selected.count(version.encode()) == 1
    alternative = selected.replace(version.encode(), ("rev:"+PREVIOUS).encode())
    tool["version"] = "rev:"+PREVIOUS
    assert tomllib.loads(alternative.decode()) == current
    return alternative


def fixture(root, subject, revision, profile):
    repo = root/"host"
    repo.mkdir()
    git(repo,"init","-q","-b","fixture-main")
    git(repo,"config","user.name","Documented worktree fixture")
    git(repo,"config","user.email","fixture@invalid")
    git(repo,"config","gc.auto","0")
    objects = Path(oid(subject,"rev-parse","--path-format=absolute","--git-path","objects")).resolve(strict=True)
    (repo/".git/objects/info/alternates").write_text(str(objects)+"\n")
    paths = ("Makefile", CONFIG, PROFILE)
    git(repo,"sparse-checkout","set","--no-cone",*("/"+p for p in (*paths,"fixture.txt",".gitignore")))
    git(repo,"update-ref","refs/heads/fixture-main",revision)
    git(repo,"reset","--hard","--quiet",revision)
    assert oid(repo,"rev-parse","HEAD") == revision
    for path in paths:
        assert (repo/path).read_bytes() == git(subject,"show",revision+":"+path)
    changed = []
    if git(repo,"ls-tree",revision,"--",LOCK):
        git(repo,"update-index","--force-remove","--",LOCK)
        changed.append(LOCK)
    if profile != (repo/PROFILE).read_bytes():
        (repo/PROFILE).write_bytes(profile)
        git(repo,"add","--",PROFILE)
        changed.append(PROFILE)
    if changed:
        git(repo,"commit","-qm","Replay independent selection from the host revision")
    head = oid(repo,"rev-parse","HEAD")
    assert sorted(oid(repo,"diff","--name-only",revision,head).splitlines()) == sorted(changed)
    assert not git(repo,"ls-tree",head,"--",LOCK) and not (repo/"tools").exists()
    git(repo,"update-ref","refs/remotes/origin/dev",head)
    blob = oid(repo,"hash-object","-w","--stdin",data=b"tracked fixture\n")
    tree = oid(repo,"mktree",data=f"100644 blob {blob}\tfixture.txt\n".encode())
    for name in FIXTURE_NAMES:
        stamp = datetime.now(timezone.utc) - timedelta(hours=1 if name=="young" else 9)
        date = stamp.isoformat(timespec="seconds")
        env = os.environ | {"GIT_AUTHOR_DATE":date,"GIT_COMMITTER_DATE":date}
        commit = oid(repo,"commit-tree",tree,"-p",head,"-m",name,env=env)
        git(repo,"worktree","add","-q","-b",name,str(root/name),commit)
        assert (root/name/"fixture.txt").read_bytes() == b"tracked fixture\n"
    (root/"old-dirty/fixture.txt").write_bytes(b"uncommitted fixture\n")
    git(repo,"worktree","lock","--reason","fixture lease",str(root/"old-locked"))
    (root/"outside").write_bytes(b"unrelated fixture\n")
    return repo, head, sorted(changed)


def state(root):
    repo = root/"host"
    records = {}
    for block in git(repo,"worktree","list","--porcelain","-z").split(b"\0\0"):
        if not block:
            continue
        fields = [part.decode() for part in block.split(b"\0") if part]
        assert fields[0].startswith("worktree ")
        path = Path(fields[0][9:])
        assert path == root/path.name and path.name in {"host", *FIXTURE_NAMES}
        records[path.name] = fields[1:]
    return dict(refs=oid(repo,"for-each-ref","--format=%(refname) %(objectname)").splitlines(),
                registered=records,head=oid(repo,"rev-parse","HEAD"),
                files={n:(root/n/"fixture.txt").read_text() if (root/n/"fixture.txt").is_file() else None for n in FIXTURE_NAMES},
                outside=digest((root/"outside").read_bytes()),
                cold=not any((repo/path).exists() for path in ("tools",LOCK,"build/tools-releases","trureturing-tools.tar.gz")))


def follow(subject, revision, root, output, phase, selected, runtime, cases=CASES):
    profile = withdraw(selected) if phase=="withdrawn" else selected
    repo, head, changed = fixture(root,subject,revision,profile)
    env = os.environ | {"MISE_DATA_DIR":str(runtime/"mise-data"),"MISE_CACHE_DIR":str(runtime/"mise-cache"),
                        "MISE_TRUSTED_CONFIG_PATHS":str(repo),"MISE_CEILING_PATHS":str(root),
                        "TRURETURING_MAINTENANCE_LOG_DIR":str(root/"audit"),
                        "CODEX_THREAD_ID":"00000000-0000-4000-8000-000000000067"}
    (output/"profile.toml").write_bytes(profile)
    save(output/"before.json",state(root))
    assert set(state(root)["registered"]) == {"host",*FIXTURE_NAMES}
    which = subprocess.run(["mise","--quiet","-C",str(repo/Path(PROFILE).parent),"exec",PROGRAM,
                            "--","sh","-c","command -v chrono-worktree"],cwd=repo,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True)
    executable = Path(which.stdout.decode().strip()).resolve(strict=True)
    assert executable.is_relative_to(runtime/"mise-data") and executable.is_file()
    for label, args in cases.items():
        if phase=="withdrawn" and label not in ("preview","force"):
            continue
        command = ["make","clean-lanes",*args]
        with (output/(label+".stdout")).open("wb") as out, (output/(label+".stderr")).open("wb") as err:
            result = subprocess.run(command,cwd=repo,env=env,stdout=out,stderr=err,timeout=300)
        save(output/(label+".json"),dict(command=command,exit=result.returncode,state=state(root)))
    return dict(fixture=str(root),head=head,changed=changed,program=digest(executable.read_bytes()))


def original_output(stdout, stderr, root, label):
    names = list(FIXTURE_NAMES) if label!="repeat" else ["young"]
    preview = label in ("preview","other-force")
    expected = []
    for name in names:
        young = name=="young"
        action = "skipped" if young else ("would_remove" if preview else "removed")
        reason = "head_not_older_than_6h" if young else "head_older_than_6h"
        expected.append(dict(event="clean_lanes_item",kind="stale_worktree",path=str(root/name),
                             branch=None,head=None,action=action,reason=reason))
    expected.append(dict(event="clean_lanes_summary",status="succeeded",mode="dry_run" if preview else "force",
                         scope="full",item_count=len(names),base_revision="display-only" if label=="other-force" else "origin/dev"))
    assert [json.loads(line) for line in stdout.splitlines()] == expected
    parts = stderr.decode().splitlines()
    marker, = [line for line in parts if line.startswith("WORKTREE_AGENT_PENDING ")]
    pending = json.loads(marker.split(" ",1)[1])
    assert pending["event"]=="worktree_agent_pending" and pending["complete"] is False and pending["pending"]==0
    surviving = list(FIXTURE_NAMES) if preview else ["young"]
    assert pending["unknown"]==[dict(path=str(root/n),branch="refs/heads/"+n,reason="creator_unknown") for n in surviving]


def verify_evidence(payload, output, *, preview_only=False):
    expected_scope = "preview" if preview_only else "full"
    assert payload.get("scope", "full") == expected_scope
    cases = PREVIEW_CASES if preview_only else CASES
    output = Path(output)
    assert re.fullmatch("[0-9a-f]{40}",payload["revision"]) and set(payload["phases"])==set(PHASES)
    assert set(payload["inputs"])=={"Makefile",CONFIG,PROFILE,SPEC}
    for path,sha in payload["inputs"].items():
        assert digest((output/"inputs"/path).read_bytes()) == sha
    selected = (output/"inputs"/PROFILE).read_bytes()
    for phase in PHASES:
        proof = payload["phases"][phase]
        folder = output/phase
        root = Path(proof["fixture"])
        assert root.is_absolute() and root.name.startswith("clean-lanes-") and root.name.endswith(".noindex")
        assert (folder/"profile.toml").read_bytes() == (withdraw(selected) if phase=="withdrawn" else selected)
        expected_changes = ([LOCK] if payload["source_lock"] else []) + ([PROFILE] if phase=="withdrawn" else [])
        assert proof["changed"]==sorted(expected_changes)
        if not expected_changes:
            assert proof["head"]==payload["revision"]
        before = read(folder/"before.json")
        assert before["head"]==proof["head"] and before["cold"] and before["outside"]==digest(b"unrelated fixture\n")
        assert set(before["registered"])=={"host",*FIXTURE_NAMES}
        assert "locked fixture lease" in before["registered"]["old-locked"]
        assert len(before["refs"])==6 and "refs/remotes/origin/dev "+proof["head"] in before["refs"]
        assert before["files"]=={n:("uncommitted fixture\n" if n=="old-dirty" else "tracked fixture\n") for n in FIXTURE_NAMES}
        for label,args in cases.items():
            if phase=="withdrawn" and label not in ("preview","force"):
                continue
            row = read(folder/(label+".json"))
            assert row["command"]==["make","clean-lanes",*args]
            observed = row["state"]
            assert all(observed[k]==before[k] for k in ("refs","head","cold","outside"))
            stdout,stderr = [(folder/(label+"."+suffix)).read_bytes() for suffix in ("stdout","stderr")]
            if phase=="withdrawn":
                assert row["exit"]==2 and observed==before
                assert re.search(rb"(unknown|unrecognized|unexpected|E_WORKTREE|usage: chrono-worktree)",stdout+stderr,re.I)
                continue
            assert row["exit"]==0
            original_output(stdout,stderr,root,label)
            if label in ("force","repeat"):
                assert observed["registered"]=={n:before["registered"][n] for n in ("host","young")}
                assert observed["files"]=={n:before["files"][n] if n=="young" else None for n in FIXTURE_NAMES}
            else:
                assert observed==before
    programs = {k:v["program"] for k,v in payload["phases"].items()}
    assert all(re.fullmatch("[0-9a-f]{64}",v) for v in programs.values())
    assert programs["selected"]==programs["restored"]!=programs["withdrawn"]
    return True


def qualify_host(worktree, *, output, require_retired=False, preview_only=False):
    if os.environ.get("GITHUB_ACTIONS")!="true" or os.environ.get("RUNNER_ENVIRONMENT")!="github-hosted":
        raise RuntimeError("use an ephemeral hosted runner for full-scope force replay")
    checkout = Path(worktree).resolve(strict=True)
    output = Path(output).resolve()
    output.mkdir(parents=True,exist_ok=True)
    revision = oid(checkout,"rev-parse","HEAD")
    assert not oid(checkout,"status","--porcelain","--untracked-files=no")
    source_lock = bool(git(checkout,"ls-tree",revision,"--",LOCK))
    if require_retired:
        assert not source_lock and not (checkout/"tools").exists()
    payload = dict(revision=revision,scope="preview" if preview_only else "full",system=platform.system(),arch=platform.machine(),source_lock=source_lock,inputs={},phases={})
    for path in ("Makefile",CONFIG,PROFILE,SPEC):
        data = git(checkout,"show",revision+":"+path)
        assert data==(checkout/path).read_bytes()
        target = output/"inputs"/path
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
        payload["inputs"][path]=digest(data)
    selected = (checkout/PROFILE).read_bytes()
    temp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    with tempfile.TemporaryDirectory(prefix="clean-lanes-cache-",dir=temp) as runt:
        for phase in PHASES:
            folder = output/phase
            folder.mkdir()
            with tempfile.TemporaryDirectory(prefix="clean-lanes-",suffix=".noindex",dir=temp) as owned:
                payload["phases"][phase]=follow(checkout,revision,Path(owned).resolve(),folder,phase,selected,Path(runt),PREVIEW_CASES if preview_only else CASES)
    verify_evidence(payload,output,preview_only=preview_only)
    return payload


def qualify_checkout(worktree, *, output):
    return qualify_host(worktree,output=output,require_retired=True)


def verify_selection(git_text, show, base, row):
    shared = HERE.parent/"same-retired-gate/filemap-caller-39726/host-clean-all/verify_final.py"
    verify_landing = runpy.run_path(str(shared))["verify_landing"]
    fixed,ordinary = [read(HERE/lane/"accepted.json") for lane in ("fixed","ordinary")]
    assert fixed["branch"].startswith("integration-") and ordinary["branch"]==row["branch"]=="dev"
    assert (row["landing"],row["head"])==(ordinary["landing"],ordinary["head"])
    for lane,receipt in (("fixed",fixed),("ordinary",ordinary)):
        assert set(receipt["jobs"])=={"macos-26","ubuntu-24.04-arm"}
        verify_landing(lane,receipt,area=HERE,profile=PROFILE,verify=verify_evidence)
    refs = {}
    for sha in (ordinary["landing"],base):
        selected = show(sha,PROFILE)
        assert digest(selected)==ordinary["pin"]["profile_sha256"]
        withdraw(selected)
        assert re.search(rb"^clean-lanes:\s*\n",show(sha,"Makefile"),re.M)
        spec = show(sha,SPEC).decode().splitlines()
        line, = [line for line in spec if "预览可回收 worktree" in line]
        assert "`make clean-lanes`" in line and "FORCE=1" in line and "make -C tools" not in line
        refs[sha]={p:git_text("rev-parse",sha+":"+p) for p in ("Makefile",PROFILE,CONFIG,SPEC)}
    return dict(command="make clean-lanes",profile=ordinary["pin"]["profile_sha256"],
                fixed=fixed["landing"],jobs=ordinary["jobs"],selected=refs)
