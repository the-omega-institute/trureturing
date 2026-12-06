"""Compare the public host notification entry and the independently pinned worker."""
from concurrent.futures import ThreadPoolExecutor
import fcntl
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import tempfile
import tomllib
import uuid

def read_command(argv, root, env):
    return subprocess.run(argv, cwd=root, env=env, capture_output=True, text=True, timeout=100)

def compare(source, snapshots, sandbox, output):
    report = {"refs": snapshots, "platform": platform.system(), "arch": platform.machine(), "modes": {}}
    for mode, revision in snapshots.items():
        with tempfile.TemporaryDirectory(dir=sandbox) as temp:
            work = Path(temp)
            main, linked = work/"origin", work/"contributor"
            main.mkdir()
            env=os.environ|{"MISE_TRUSTED_CONFIG_PATHS":str(work),"MISE_CEILING_PATHS":str(work)}
            files=["Makefile",".gitignore",".chrono-harness/worktree.json",".config/mise/conf.d/chrono-worktree.toml",
                   "Meta/worktree-notify/mise.toml","Meta/worktree-allocator/mise.toml","lean-toolchain","lake-manifest.json"]
            for path in files:
                dest=main/path
                dest.parent.mkdir(parents=True,exist_ok=True)
                dest.write_bytes(subprocess.check_output(["git","show",revision+":"+path],cwd=source))
            def git(root,*args):
                return subprocess.check_output(["git",*args],cwd=root,env=env)
            git(main,"init","-qb","dev")
            git(main,"add",".")
            git(main,"-c","user.name=Fixture","-c","user.email=fixture@example.com","commit","-qm","Selected worktree host inputs")
            git(main,"worktree","add","--detach","-q",str(linked),"HEAD")
            remote=work/"remote.git"
            git(main,"clone","--bare","-q",str(main),str(remote))
            git(main,"remote","add","origin",str(remote))
            queue=main/".git/worktree-maintenance"
            # Migrate only the notification profile. The worker reads its ordinary host profile.
            def pin_at(path,scope):
                p=tomllib.loads((main/path).read_bytes().decode())["tools"]["http:chrono-worktree"]
                cmd=["mise",*scope,"install","http:chrono-worktree"]
                read_command(cmd,main,env).check_returncode()
                proc=read_command(["mise",*scope,"which","chrono-worktree","--tool","http:chrono-worktree"],main,env)
                proc.check_returncode()
                binary=Path(proc.stdout.strip())
                architecture={"Linux":"linux-x64","Darwin":"macos-arm64"}[platform.system()]
                with binary.open("rb") as f: stamp=hashlib.file_digest(f,"sha256").hexdigest()
                assert p["platforms"][architecture]["checksum"]=="sha256:"+stamp
                return binary,{"version":p["version"],"sha256":stamp}
            _, notified=pin_at(files[4],["-C","Meta/worktree-notify"])
            worker, worker_pin=pin_at(files[3],[])
            row={"ref":revision,"notifier":notified,"worker":worker_pin,"calls":[]}
            report["modes"][mode]=row
            def notify(root):
                proc=read_command(["make","--no-print-directory","worktree-maintenance-notify"],root,env)
                return {"make_exit":proc.returncode,"receipt":json.loads(proc.stdout),"stderr":proc.stderr.strip()}
            def sweep():
                proc=read_command([str(worker),"host-maintenance","--host-root","."],main,env)
                proc.check_returncode()
                return json.loads(proc.stdout)["requests_consumed"]
            def checkpoint():
                output.write_text(json.dumps(report,indent=2)+"\n")
            a=notify(main);row["calls"].append(a);checkpoint()
            assert a["make_exit"]==0 and a["receipt"]=={"status":"queued","service_installed":False},a
            (queue/"service.json").write_text("{}")
            with (queue/"lock").open("a") as lock:
                fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
                with ThreadPoolExecutor(4) as pool:
                    burst=list(pool.map(notify,[main,linked,main,linked]))
                assert all(r["make_exit"]==0 and r["receipt"]=={"status":"queued","service_installed":True} for r in burst),burst
                row["calls"].extend(burst); row["busy_consumed"]=sweep()
                assert row["busy_consumed"]==0
            markers=[p.name for p in (queue/"requests").iterdir()]
            assert len(set(markers))==5 and all(len(s)==32 and len(bytes.fromhex(s))==16 for s in markers)
            row["marker_versions"]=[uuid.UUID(hex=s).version for s in markers]
            if mode!="rollback":assert all(v==4 for v in row["marker_versions"])
            row["consumed"]=sweep(); assert row["consumed"]==5
            allocation=read_command(["make","--no-print-directory","worktree","KIND=governance","NAME=consumer-trial",
                                      "DEST="+str(work/"assigned"),"BASE=HEAD","ALLOW_LOW_DISK=1"],main,env)
            result=json.loads(allocation.stdout)
            row["allocation"]={"exit":allocation.returncode,"status":result.get("status"),"maintenance":result.get("maintenance"),"error":result.get("error")}
            checkpoint()
            assert allocation.returncode==0 and result["maintenance"]["status"]=="queued" and sweep()==1,row["allocation"]
            (queue/"requests").rmdir();(queue/"requests").write_text("occupied")
            refused=notify(linked);row["calls"].append(refused);checkpoint()
            assert refused["make_exit"]==2 and refused["receipt"]["status"]=="unavailable" and "Error 1" in refused["stderr"]
            for checkout in (main,linked,work/"assigned"):
                assert all(not (checkout/p).exists() for p in ("tools","Meta/tools-release.json","build/tools-releases"))
    assert report["modes"]["candidate"]["notifier"]==report["modes"]["restored"]["notifier"]
    assert report["modes"]["candidate"]["notifier"]!=report["modes"]["rollback"]["notifier"]
    assert len({v["worker"]["sha256"] for v in report["modes"].values()})==1
    return report

if __name__=="__main__":
    source=Path(os.environ["NOTIFY_SOURCE"])
    sandbox=Path(os.environ["NOTIFY_SANDBOX"])
    output=Path(os.environ["NOTIFY_OUT"])
    compare(source,json.loads(os.environ["NOTIFY_REFS"]),sandbox,output)
