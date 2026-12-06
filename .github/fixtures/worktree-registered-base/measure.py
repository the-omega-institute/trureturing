"""Compare the public Make entry on registered checkouts with independent Git histories."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import worktree_pool as pool

def snapshot(host, target):
    git = pool.git
    admin = Path(git("rev-parse", "--absolute-git-dir", cwd=target))
    return dict(head=git("rev-parse","HEAD",cwd=target), refs=git("for-each-ref","--format=%(refname) %(objectname)","refs/heads",cwd=host),
                inventory=git("worktree","list","--porcelain",cwd=host), registration=(admin/"agent-state.json").read_text(),
                tracked=(target/"resume-contributor.txt").read_text(), untracked=(target/"untracked-pool-contributor.txt").read_text())

def disk_paths(stdout,host,path,expected):
    events = [v for l in stdout.splitlines() if l.startswith(b"{") and (v:=json.loads(l)).get("event")=="worktree_disk"]
    assert [v["path"] for v in events] == ([str(host),path] if expected else []),events
    for value in events:
        assert 0 <= value["available_bytes"] <= value["total_bytes"] and value["total_bytes"] > 0
        observed=Path(value["measured_path"])
        assert observed.exists() and observed.resolve() in [host.resolve(), (host/path).resolve(), (host/path).resolve().parent]
    return events

def measure(plan,archive,out,modes):
    src=Path.cwd().resolve()
    out=out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    report_path=out/"comparison.json"
    rows=json.loads(report_path.read_bytes()) if report_path.exists() else dict(platform=sys.platform,arch=os.uname().machine,commands={})
    def save():
        tmp=report_path.with_suffix(".part")
        tmp.write_text(json.dumps(rows,indent=2)+"\n")
        tmp.replace(report_path)
    assert hashlib.file_digest(archive.open("rb"),"sha256").hexdigest()==plan["aggregate"]["sha256"]
    for mode in modes:
        revision = plan[{"historical":"baseline","withdrawn":"baseline","ordinary":"head"}.get(mode,mode)]
        with tempfile.TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP",out)) as scratch:
            root=Path(scratch).resolve()
            host=root/"host"
            host.mkdir()
            files=plan["common"] + (["Meta/tools-release.json"] if mode in ("ordinary","historical") else [])
            for name in files:
                dest=host/name
                dest.parent.mkdir(exist_ok=True,parents=True)
                dest.write_bytes(subprocess.check_output(["git","-C",src,"show",revision+":"+name]))
            binary=root/"bin";binary.mkdir()
            (binary/"python3").symlink_to(sys.executable)
            original=dict(os.environ)
            os.environ.update(PATH=str(binary)+os.pathsep+original["PATH"],MISE_CEILING_PATHS=str(root),MISE_TRUSTED_CONFIG_PATHS=str(root),
                              MSBUILDDISABLENODEREUSE="1",DOTNET_CLI_USE_MSBUILD_SERVER="0",DOTNET_CLI_TELEMETRY_OPTOUT="1",DOTNET_NOLOGO="1")
            os.environ.pop("DEST",None)
            os.chdir(host)
            try:
                git=pool.git
                git("init","-qb","dev")
                git("add","-f",".")
                git("-c","user.name=Fixture","-c","user.email=test@example.org","commit","-qm","Registered host")
                git("clone","-q","--bare",host,root/"remote.git")
                git("remote","add","origin",root/"remote.git")
                git("fetch","-q","origin")
                git("remote","add","unavailable",str(root/"missing-remote.git"))
                if mode in ("ordinary","historical"):
                    cache=host/"build/tools-releases"
                    cache.mkdir(parents=True)
                    shutil.copyfile(archive,cache/(plan["aggregate"]["sha256"]+".tar.gz"))
                verifier=pool.common["verifier"]()
                base=git("-c","user.name=Fixture","-c","user.email=test@example.org","commit-tree",git("rev-parse","HEAD^{tree}"),"-p","HEAD","-m","Separate history")
                for where in ("conventional","relocated"):
                    with pool.registration(where) as (target,name,who):
                        assert subprocess.run(["git","merge-base","--is-ancestor",base,"HEAD"],cwd=target).returncode==1
                        for selection in ("any","exact"):
                            variants=["diverged","invalid","unreachable"] if mode not in ("head","historical") else ["diverged","no-override","invalid","unreachable","compatible"]
                            for variant in variants:
                                label="-".join((mode,where,selection,variant))
                                if label in rows["commands"]:continue
                                requested=(str(target) if selection=="exact" else "../trureturing-"+name)
                                value=base if variant in ("diverged","no-override") else {"invalid":"refs/heads/no-such-base","unreachable":"unavailable/dev","compatible":"HEAD"}[variant]
                                argv=["make","--no-print-directory","worktree","WORKTREE_ALLOCATOR=legacy","KIND=governance","NAME="+name,
                                      "BASE="+value,"ALLOW_LOW_DISK="+str(int(variant!="no-override")),"WORKTREE_AGENT_ID="+who,
                                      "TRURETURING_REG_MANIFEST="+str(verifier)]
                                if selection=="exact":argv.append("DEST="+requested)
                                initial=snapshot(host,target)
                                queue=pool.common["queue"](host)
                                prev=git("rev-parse","HEAD",cwd=target)
                                op=subprocess.run(argv,capture_output=True,timeout=900)
                                for stream in ("stdout","stderr"):
                                    (out/(label+"."+stream)).write_bytes(getattr(op,stream))
                                later=pool.common["queue"](host)
                                assert queue<=later
                                delta=len(later-queue)
                                after=snapshot(host,target)
                                if variant=="compatible":
                                    # A successful resume can serialize the same ownership record again.
                                    for state in (initial,after):
                                        state["registration"]=json.loads(state["registration"])
                                assert after==initial,(label,{k:(v,after[k]) for k,v in initial.items() if v!=after[k]})
                                reasons=[l for l in op.stderr.decode().splitlines() if l.startswith("WORKTREE_FAILED ")]
                                status=dict(argv=argv,host=revision,exit=op.returncode,queued=delta,reasons=reasons,
                                            original_head=prev,preserved=True,stdout_sha256=hashlib.sha256(op.stdout).hexdigest(),stderr_sha256=hashlib.sha256(op.stderr).hexdigest())
                                if variant=="compatible":
                                    assert op.returncode==0 and delta==1,(label,op.stderr[-1200:])
                                    receipt,=[v for l in op.stdout.splitlines() if l.startswith(b"{") and (v:=json.loads(l)).get("event")=="worktree_init"]
                                    assert receipt["status"]=="reused" and receipt["path"]==str(target)
                                    status["receipt"]=receipt
                                elif mode in ("withdrawn","rollback"):
                                    assert op.returncode==2 and delta==0 and b"Meta/tools-release.json" in op.stderr,(label,op.stderr[-1000:])
                                elif variant in ("invalid","unreachable"):
                                    assert op.returncode==2 and delta==0 and len(reasons)==1,(label,reasons,op.stderr[-1200:])
                                    failure=json.loads(reasons[0].removeprefix("WORKTREE_FAILED "))
                                    diagnostic=subprocess.run(["git","fetch","--prune","--no-write-fetch-head","--","unavailable"] if variant=="unreachable" else
                                        ["git","rev-parse","--verify","--end-of-options",value+"^{commit}"],capture_output=True)
                                    assert diagnostic.returncode!=0
                                    reason=diagnostic.stderr.decode().strip()
                                    requested_path=str((host/requested).resolve())
                                    branch="lane/governance/"+name
                                    expected={"event":"worktree_init","status":"failed","branch":branch,"path":requested_path,"target":requested_path,
                                              "stage":"preflight","base_revision":value,"removed_worktrees":[],"reason":reason,"cleanup_error":None,
                                              "retained_material":{"branch":branch,"path":requested_path},"recovery_result":None,
                                              "recovery_action":'rerun make worktree with the same KIND/NAME/DEST; or reclaim the registered target with make worktree-remove'}
                                    assert failure==expected,(label,failure,expected)
                                    status["failure"]=failure
                                    messages=[json.loads(l.partition(" ")[2]) for l in op.stderr.decode().splitlines() if l.startswith("WORKTREE_AGENT_PENDING ")]
                                    assert len(messages)==1 and messages[0]["agent"]==who and messages[0]["complete"] and not messages[0]["unknown"]
                                    status["pending"]=messages[0]
                                    status["disk"]=disk_paths(op.stdout,host,requested,True)
                                else:
                                    assert op.returncode==2 and delta==1 and reasons==["WORKTREE_FAILED incompatible_base"],(label,delta,op.stderr[-1100:])
                                    messages=[json.loads(l.partition(" ")[2]) for l in op.stderr.decode().splitlines() if l.startswith("WORKTREE_AGENT_PENDING ")]
                                    assert len(messages)==1 and messages[0]["agent"]==who and messages[0]["complete"] and not messages[0]["unknown"]
                                    status["pending"]=messages[0]
                                    status["disk"]=disk_paths(op.stdout,host,requested,variant!="no-override")
                                rows["commands"][label]=status
                                print(label,op.returncode,delta,flush=True)
                                save()
            finally:
                os.chdir(src)
                os.environ.clear()
                os.environ.update(original)
    return rows

if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("selection",type=Path);parser.add_argument("archive",type=Path);parser.add_argument("output",type=Path)
    parser.add_argument("modes",nargs="*",default=["historical","withdrawn","head","rollback","restored","ordinary"])
    args=parser.parse_args();measure(json.loads(args.selection.read_bytes()),args.archive.resolve(),args.output,args.modes)
