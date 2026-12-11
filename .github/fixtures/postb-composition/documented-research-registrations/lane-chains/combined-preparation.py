"""Replay both adopted post-B components in order against the same historical delivery."""
import difflib
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shlex
import subprocess
import sys
import tempfile

area = Path(__file__).resolve().parent
root = area.parents[1]
post = root / "documented-postb-readiness"
ci = root / "documented-ci-reading"
pq = runpy.run_path(str(post / "host-delivery/qualify_brief.py"))
cq = runpy.run_path(str(ci / "host-delivery/qualify_brief.py"))
load = lambda p: json.loads(p.read_bytes())
sha = lambda b: hashlib.sha256(b).hexdigest()
revision = "d19264cd13a32872927340e4d6db0dd6ea4bfab0"
slug = "the-omega-institute/trureturing"
receipt = area / "combined-preparation"
receipt.mkdir(exist_ok=True)
profiles = ("postb-readiness","final-ci-reading","final-ci-body")
data = load(post / "ordinary/candidate.json")["pin"]
ci_bind = load(ci / "ordinary/candidate.json")["pin"]
sample = data["sample"]
original_ci = ci_bind["original"]["accepted-19277"]
origin = "https://github.com/"+slug+".git"
def call(args, *, cwd=None, env=None):
    return subprocess.check_output(list(map(str,args)),cwd=cwd,env=env)
def file_at(path):
    target = receipt / "frozen-host" / path
    if not target.exists():
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(call(["gh","api","--allow-escape-sequences","-H","Accept: application/vnd.github.raw+json",f"repos/{slug}/contents/{path}?ref={revision}"]))
    return target.read_bytes()
def put(path, content):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(content)
def save(path,obj): put(path,(json.dumps(obj,indent=2)+"\n").encode())

with tempfile.TemporaryDirectory(dir=area) as folder:
    work = Path(folder).resolve()
    host = work/"host"
    tree = work/"delivered"
    # Reuse the existing immutable commit and six trees through a read-only Git alternate.
    # Limit missing blobs to this isolated receiver and the recorded GitHub remote.
    for repo in (host,tree):
        pq["repository"](repo,slug)
        put(repo/".git/objects/info/alternates",os.fsencode(os.environ.get("REVIEW_GIT_OBJECTS",root.parents[2]/".git/objects"))+b"\n")
    for name in profiles:
        path="Meta/"+name+"/mise.toml"
        put(host/path,file_at(path))
    guide=file_at("skills/autonomous-research/SKILL.md").decode()
    lock=file_at("Meta/tools-release.json")
    assert not (host/"tools").exists()
    assert data["manual"]["command"] in guide and ci_bind["manual"]["command"] in guide
    for repo in (host,tree):
        call(["git","-C",repo,"update-ref","HEAD",sample["headRefOid"]])
        call(["git","-C",repo,"update-ref","refs/remotes/origin/dev",sample["base"]])
    assert set(call(["git","-C",tree,"diff","--name-only","origin/dev...HEAD"]).decode().splitlines())==set(sample["files"])
    # Materialize only the original six changed files if the renderer requests their Git blobs.
    # Fetch uses the recorded delivery's exact refs, avoiding unrelated moving dev objects.
    mirror=work/"observed-upstream.git"
    call(["git","init","--bare","-q",mirror])
    put(mirror/"objects/info/alternates",os.fsencode(os.environ.get("REVIEW_GIT_OBJECTS",root.parents[2]/".git/objects"))+b"\n")
    for ref,obj in [("refs/heads/dev",sample["base"]),("refs/pull/19277/head",sample["headRefOid"])]:
        call(["git","-C",mirror,"update-ref",ref,obj])
    binpost=pq["controls"](work,sample)
    wrapper=binpost/"git"
    rewrite = shlex.quote("url."+str(mirror)+".insteadOf="+origin)
    wrapper.write_text('#!/bin/sh\nif [ "$1" = fetch ]; then exec /usr/bin/git -c '+rewrite+' "$@"; fi\nexec /usr/bin/git "$@"\n')
    wrapper.chmod(0o755)
    bci=work/"ci-bin"
    gh=bci/"gh"; put(gh,("#!"+sys.executable+"\n"+cq["stub_contents"]()).encode());gh.chmod(0o755)
    env=os.environ | dict(MISE_DATA_DIR=str(receipt/"tools-data"),MISE_CACHE_DIR=str(receipt/"mise-cache"),MISE_STATE_DIR=str(receipt/"mise-state"),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(work),MISE_QUIET="1",OP_SCRATCH=str(work/"scratch"),OP_STATE=str(work/"runtime-state"),SSHX_HOME=str(work/"flights"),SAMPLE=json.dumps(sample),TRURETURING_RESEARCH_REPOSITORY=str(host),OBS=str(ci/"observation"),NUMBER="19277")
    for name,tools in [("postb-readiness",[pq["CI"],pq["SCRIBE"]]),("final-ci-reading",[cq["CI"]]),("final-ci-body",[cq["SCRIBE"]])]:
        call(["mise","-C",host/"Meta"/name,"install",*tools],cwd=host,env=env)
    def resolve(tool, binary, profile):
        p=Path(call(["mise","-C",host/"Meta"/profile,"which","--tool",tool,binary],env=env,cwd=host).decode().strip())
        return sha(p.read_bytes())
    identities={"postb":resolve(pq["CI"],"trureturing-postb-ready","postb-readiness"),"reviews":resolve(pq["SCRIBE"],"trureturing-scribe","postb-readiness"),"ci":resolve(cq["CI"],"trureturing-final-ci","final-ci-reading"),"body":resolve(cq["SCRIBE"],"trureturing-scribe","final-ci-body")}
    platform="macos-aarch64" if sys.platform=="darwin" else "linux-aarch64"
    assert identities=={k:rel["platforms"][platform]["binary"] for k,rel in [("postb",data["release"]),("reviews",data["scribe"]),("ci",ci_bind["ci"]),("body",ci_bind["release"])]}
    def command(profile, args, manual):
        a=shlex.split(manual["command"])
        a[2]=str(host/"Meta"/profile)
        a[a.index("$PWD")]=str(host)
        a[-2:]=args
        return a
    reference=post/"local-issued/guide"
    relocated={}
    expected_content={}
    for old in reference.glob("review-*.md"):
        body=old.read_bytes()
        old_tree=re.search(rb"Local worktree with the branch checked out: `([^`]+)`",body)[1]
        old_envelope=re.search(rb"Implementation seat's envelope \(data, not authority\): `([^`]+)`",body)[1]
        new_envelope=work/"flights"/sample["flight"]/"attempt-1/result.json"
        assert old_tree in body and old_envelope in body
        if old_tree.startswith(b"/"): body=body.replace(old_tree,os.fsencode(tree))
        if old_envelope.startswith(b"/"): body=body.replace(old_envelope,os.fsencode(new_envelope))
        expected_content[old.name]=body
        relocated[old.name]=sha(expected_content[old.name])
    assert len(relocated)==6
    rows=[]
    for mode in ("ordinary","without-archive-lock"):
        if mode=="ordinary": put(host/"Meta/tools-release.json",lock)
        else: (host/"Meta/tools-release.json").unlink()
        assert not (host/"tools").exists()
        for label,readiness,final,code in [("accepted","green","accepted-19277",0),("not-green","not-green",None,13),("missing-flight","missing-flight",None,11),("stale-head","green","head-drift",13)]:
            target=receipt/mode/label;target.mkdir(parents=True,exist_ok=True)
            for n in ("post-calls","calls.jsonl","edited.md"):
                (target/n).unlink(missing_ok=True)
            pq["write_inputs"](work,tree,sample,readiness)
            e=env|dict(PATH=str(binpost)+os.pathsep+env["PATH"],CASE=readiness,RECEIPTS=str(target/"post-calls"))
            first=subprocess.run(command("postb-readiness",["op-fuluo","19277"],data["manual"]),cwd=host,env=e,capture_output=True)
            (target/"post.stdout").write_bytes(first.stdout);(target/"post.stderr").write_bytes(first.stderr)
            briefs={p.name:sha(p.read_bytes()) for p in (work/"scratch/briefs").glob("review-*.md")}
            ready=b"READY" in first.stdout.splitlines()
            edited=None
            if final is None:
                assert first.returncode==code and not ready and not briefs, (first.returncode,first.stderr)
            else:
                if first.returncode==0 and briefs!=relocated:
                    item=next(k for k in relocated if briefs[k]!=relocated[k])
                    got=(work/"scratch/briefs"/item).read_bytes()
                    print("".join(difflib.unified_diff(expected_content[item].decode().splitlines(True),got.decode().splitlines(True),n=0))[:6000],flush=True)
                assert first.returncode==0 and ready and briefs==relocated, (first.returncode, first.stderr,first.stdout,briefs)
                head=call(["gh","pr","view","19277","-R",slug,"--json","headRefOid","-q",".headRefOid"],cwd=host,env=e).decode().strip()
                assert head==sample["headRefOid"]
                e=env|dict(PATH=str(bci)+os.pathsep+env["PATH"],CASE=final,OUTPUT=str(target))
                second=subprocess.run(command("final-ci-reading",["19277",head],ci_bind["manual"]),cwd=host,env=e,capture_output=True)
                (target/"ci.stdout").write_bytes(second.stdout);(target/"ci.stderr").write_bytes(second.stderr)
                assert second.returncode==code,(second.returncode,second.stdout,second.stderr)
                if code==0:
                    edited=sha((target/"edited.md").read_bytes());assert edited==original_ci["edited"]
                    for p in (work/"scratch/briefs").glob("review-*-r1.md"):put(target/p.name,p.read_bytes())
                    evidence=target/"resource-gate.json"
                    subprocess.run([sys.executable,area/"live-resource-gate.py"],env=os.environ|dict(LIVE_REVIEW_TREE=str(tree),LIVE_REVIEW_BRIEFS=str(work/"scratch/briefs"),LIVE_REVIEW_EVIDENCE=str(evidence)),check=True)
                    joined=load(evidence)["readings"]
                    assert len(joined)==3 and all(record["brief_sha256"]==briefs["review-op-fuluo-"+record["role"]+"-r1.md"] for record in joined)
                else: assert not (target/"edited.md").exists()
            rows.append(dict(mode=mode,case=label,postb_exit=first.returncode,ci_exit=code if final else None,ready=ready,briefs=briefs,edited_sha256=edited))
            print(mode,label,code,flush=True)
    assert [r|{"mode":"same"} for r in rows[:4]]==[r|{"mode":"same"} for r in rows[4:]]
    save(receipt/"verified.json",dict(host_inputs=revision,components=identities,rows=rows,workflow=ci_bind["examples"]["19277"]["workflow"],delivery=sample["url"]))

