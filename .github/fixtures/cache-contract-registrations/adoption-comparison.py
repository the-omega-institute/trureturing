"""Exercise the old CLI and a candidate in its installed layout against the archived PR-cache fixtures."""
import base64
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import socket
import socketserver
import subprocess
import sys
import tarfile
import tempfile
import threading
from unittest import mock

AREA = Path(__file__).resolve().parent
SOURCE = "9a1740e55c7f8d0419d8049aea47a6e05488db38"
HOST_TREE = "77fcab1394c4aa331530ddef782f6ea98d5eca54"
REGISTRY_DIGEST = "d42bd541be9f0dd4873ce0767c9347cab4092aa540d055a259a25359f5f7c340"
PROGRAM = "tools/scripts/worktree/lean_pr_cache.py"
PROGRAM_DIGEST = "c6c29ea82d6f932ee0386ecd264b327d12f4da666370ab0da253a7654eebdc43"
TESTS_DIGEST = "6c26ce3fa19c366f939e61d664428719c8b82bb5db1d2619a0e557ae90d14c94"
CASES = (
    "source_pr_retrieves_preparation_without_target_seed_and_preserves_native_files",
    "merge_activates_at_actual_event_checkout_without_second_publisher",
    "old_preparation_adopts_native_members_and_discards_retired_reports",
    "manual_and_automatic_long_fallback_can_adopt_same_merge",
    "actual_merge_source_tree_drift_is_left_to_native_increment",
    "unmerged_closed_unmerged_and_wrong_event_never_activate_for_target",
    "changed_source_head_and_unrelated_pr_cannot_use_old_preparation",
    "missing_expired_or_unfinished_preparation_is_not_successful_handoff",
    "preparation_identity_partition_runtime_attempt_and_synthetic_parents_fail_closed",
    "incompatible_preparation_still_rejects_invalid_identity",
    "attempt_status_is_immutable_and_artifact_time_must_belong_to_it",
    "association_retries_only_failed_page_before_adoption",
    "source_pr_can_revoke_opt_in_during_download",
    "sharded_preparation_packs_and_adopts_without_actions_cache",
    "sharded_preparation_installs_bundled_and_referenced_files_together",
)
RUN = subprocess.run
FIXTURES = "tools/tests/StrataLint.ScriptTests/Fixtures"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git(repository, *arguments):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", repository, *arguments])


def checkout(directory):
    tools = Path(os.environ.get("ADOPTION_TOOLS_REPO", AREA.parents[1]/"documented-lean-project/inspector-test-owners/tools"))
    paths = ["tools/scripts", FIXTURES, "tools/lean-inspector", "tools/lean-inspector-reg"]
    with tarfile.open(fileobj=io.BytesIO(git(tools, "archive", SOURCE, *paths))) as archive:
        archive.extractall(directory, filter="data")
    host = AREA.parents[1]/"documented-workflow-registrations/playbook-and-content/host.git"
    registry = "Meta/ci-cache-paths.json"
    local_registry = os.environ.get("ADOPTION_REGISTRY")
    registry_bytes = Path(local_registry).read_bytes() if local_registry else git(host, "show", HOST_TREE+":"+registry)
    assert digest(registry_bytes) == REGISTRY_DIGEST
    (directory/"Meta").mkdir()
    (directory/registry).write_bytes(registry_bytes)
    original = directory / PROGRAM
    assert digest(original.read_bytes()) == PROGRAM_DIGEST
    return original


GH = """#!/usr/bin/env python3
import base64, json, os, socket, sys
with socket.create_connection(('127.0.0.1',int(os.environ['ADOPTION_FIXTURE_PORT']))) as client:
    with client.makefile('rwb') as stream:
        stream.write(json.dumps(sys.argv[1:]).encode()+b'\\n')
        stream.flush()
        status,stdout,stderr=json.loads(stream.readline())
sys.stdout.buffer.write(base64.b64decode(stdout))
sys.stderr.buffer.write(base64.b64decode(stderr))
sys.exit(status)
"""

RESTORE = """import json, os, sys
from pathlib import Path
sys.path.insert(0,os.environ['ADOPTION_FIXTURE_LIB'])
import lean_actions_shards as shards
assert sys.argv[1]=='restore-preparation'
root=Path(os.environ['GITHUB_WORKSPACE']); folder=Path(sys.argv[2])
record=shards.read_index(folder/'project.json',shards.binding(root,'complete'),'complete')
result=shards.install(root,record,require_complete=True,preparation=folder)
raise SystemExit(0 if result['complete'] else 3)
"""


class ApiHandler(socketserver.StreamRequestHandler):
    def handle(self):
        try:
            status,stdout,stderr = self.server.reply(json.loads(self.rfile.readline()))
        except Exception as exc:
            self.server.errors.append(str(exc))
            status,stdout,stderr = 97,b"",str(exc).encode()
        self.wfile.write(json.dumps([status,base64.b64encode(stdout).decode(),base64.b64encode(stderr).decode()]).encode()+b"\n")


def snapshot(root, env):
    marker=root/"build/lean-cache/pr-adopted.json"
    contents=json.loads(marker.read_bytes()) if marker.is_file() else None
    if contents:
        assert contents["repository"] == str(root.resolve())
        contents["repository"] = "<fixture>"
    members={}
    for file in sorted((root/".lake").rglob("*")):
        name=file.relative_to(root).as_posix()
        if file.is_symlink():
            members[name]=dict(link=os.readlink(file))
        elif file.is_file():
            members[name]=dict(sha256=digest(file.read_bytes()),mode=oct(file.stat().st_mode & 0o777))
    def outputs(key):
        path=Path(env[key])
        return [line.replace(str(root),"<fixture>") for line in path.read_text().splitlines()] if path.is_file() else []
    return dict(marker=contents,files=members,outputs=outputs("GITHUB_OUTPUT"),environment=outputs("GITHUB_ENV"))


def exercise(case, command, directory, server, observations, run_command=RUN):
    def invoke(*, env=None, api=None, association=None, cache_action=None, require_pr_opt_in=False, pr_read=None):
        root=case.root
        download=mock.Mock()
        calls=[]
        def reply(argv):
            assert argv[0]=="api" and "--method" not in argv, argv
            endpoint=next(a for a in argv if a.startswith("repos/owner/repository/"))
            route=endpoint.removeprefix("repos/owner/repository/")
            calls.append(route)
            if route=="actions/artifacts/81/zip":
                download()
                return 0,case.zipped.read_bytes(),b""
            if route=="pulls/12" and pr_read is not None:
                response=pr_read(["gh",*argv])
                return response.returncode,response.stdout,response.stderr
            if route.startswith("commits/") and association is not None:
                status,body,stderr,code=association(route)
            else:
                status,body,stderr,code="200 OK",json.dumps((api or case.api)("owner/repository",route)),"",0
            prefix=f"HTTP/2.0 {status}\r\nX-Fixture: fixture\r\n\r\n" if "--include" in argv and status else ""
            return code,(prefix+body).encode(),stderr.encode()
        server.reply=reply
        actual_env=dict(env or case.env,GITHUB_WORKSPACE=str(root),RUNNER_TEMP=str(directory),
                        ADOPTION_FIXTURE_PORT=str(server.server_address[1]),
                        ADOPTION_FIXTURE_LIB=str(directory/"tools/scripts/worktree"))
        actual_env["PATH"]=str(directory/"bin")+os.pathsep+actual_env["PATH"]
        argv=[*command,root]
        if cache_action:
            runtime=([sys.executable,directory/"fixture-restore.py"] if list(cache_action)==["/fixture/node","/fixture/cache-action"] else cache_action)
            argv.extend(["--cache-action",*runtime])
        if require_pr_opt_in:
            argv.append("--require-pr-opt-in")
        result=run_command(argv,cwd=root,env=actual_env,capture_output=True,text=True,timeout=90)
        assert not server.errors,server.errors
        rows=[json.loads(line.removeprefix("LEAN_PR_CACHE ")) for line in result.stdout.splitlines() if line.startswith("LEAN_PR_CACHE ")]
        normalized=[]
        for item in rows:
            row=dict(item)
            if "downloaded_bytes" in row:
                assert row.pop("downloaded_bytes")==case.zipped.stat().st_size
                assert all(isinstance(row.pop(k),(int,float)) for k in ("download_seconds","unpack_seconds"))
            normalized.append(row)
        observations.append(dict(exit=result.returncode,rows=normalized,calls=calls,state=snapshot(root,actual_env)))
        if result.returncode:
            raise ValueError(result.stderr.strip())
        assert rows,(argv,result.stdout[-300:],result.stderr[-300:])
        return rows[-1],download
    case.adopt=invoke


# The isolated subprocess keeps its embedded program. The audit hook adds a single
# test-only I/O failure or reports the actual POSIX lock request to the parent.
AUDIT = r"""
import errno, os, sys, pathlib, socket, fcntl, json
mode=os.environ["ADOPTION_TEST_MODE"]
root=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
def observe(event,args):
    if mode=="write-failure" and event=="os.rename":
        src,dst=map(pathlib.Path,args[:2])
        if src.parent.name.startswith(".adopt-") and src.name=="build" and dst==root/".lake/build":
            assert (root/".lake/packages/mathlib/scripts/bench/size/run").is_file()
            assert (src.parent/"previous/packages/old-packages").read_text()=="old packages"
            assert (src.parent/"previous/build/old-build").read_text()=="old build"
            (root/"failed-write-seen").write_text("packages installed; both old directories saved")
            raise OSError(errno.EIO,"fixture interrupted native installation after packages")
    if mode=="concurrent" and event=="fcntl.flock" and args[1]==fcntl.LOCK_EX:
        st=os.fstat(args[0])
        if (st.st_dev,st.st_ino)==(root.stat().st_dev,root.stat().st_ino):
            with socket.create_connection(("127.0.0.1",int(os.environ["ADOPTION_TEST_NOTIFY"]))) as sock:
                sock.sendall(os.environ["ADOPTION_TEST_CHILD"].encode())
sys.addaudithook(observe)
"""

def transaction_cases(case_type, command, directory, server):
    instrument=directory/"transaction-interpreter"
    instrument.mkdir()
    # Only wrap the installed transport executable. gh and cache fixtures invoke
    # ordinary Python and are forwarded verbatim to the same interpreter.
    wrapper=instrument/"python3"
    wrapper.write_text("#!"+sys.executable+"\nimport os,sys\nargs=sys.argv[1:]\n"
                       +"if args[:3]==['-I','-B','-c']:\n    args[3]="+repr(AUDIT)+"+'\\n'+args[3]\n"
                       +"os.execv(sys.executable,[sys.executable,*args])\n")
    wrapper.chmod(0o755)
    case=case_type()
    case.setUp()
    try:
        case.preparation()
        case.merged()
        for name in ("packages","build"):
            prior=case.root/".lake"/name/("old-"+name)
            prior.parent.mkdir(parents=True);prior.write_text("old "+name)
        before=snapshot(case.root,case.env)["files"]
        observations=[]
        def inject(argv,**opts):
            opts["env"]=dict(opts["env"],PATH=str(instrument)+os.pathsep+opts["env"]["PATH"],ADOPTION_TEST_MODE="write-failure")
            return RUN(argv,**opts)
        exercise(case,command,directory,server,observations,inject)
        try: case.adopt()
        except ValueError as err: assert "fixture interrupted native installation after packages" in str(err),err
        else: raise AssertionError("Injected write did not fail")
        assert (case.root/"failed-write-seen").is_file()
        failed=observations[-1]
        assert failed["exit"] and failed["state"]["files"]==before and failed["state"]["marker"] is None
        assert not list((case.root/".lake").glob(".adopt-*"))

        race=[]
        def compete(argv,**opts):
            expected=dict(opts["env"]);children=[];receipts=[]
            with (socket.socket() as listener):
                listener.bind(("127.0.0.1",0));listener.listen(2);listener.settimeout(20)
                fd=os.open(case.root,os.O_RDONLY)
                try:
                    fcntl.flock(fd,fcntl.LOCK_EX)
                    for label in ("one","two"):
                        env=dict(expected,PATH=str(instrument)+os.pathsep+expected["PATH"],ADOPTION_TEST_MODE="concurrent",
                                 ADOPTION_TEST_NOTIFY=str(listener.getsockname()[1]),ADOPTION_TEST_CHILD=label,
                                 GITHUB_OUTPUT=str(directory/("outputs-"+label)),GITHUB_ENV=str(directory/("env-"+label)))
                        children.append((subprocess.Popen(argv,cwd=case.root,env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True),env))
                    arrivals=set()
                    for _ in children:
                        connection,_=listener.accept()
                        with connection:arrivals.add(connection.recv(20).decode())
                    assert arrivals=={"one","two"} and all(child.poll() is None for child,_ in children)
                finally:
                    os.close(fd)
                for child,env in children:
                    try: stdout,stderr=child.communicate(timeout=90)
                    except subprocess.TimeoutExpired:
                        child.kill();child.communicate();raise
                    result=subprocess.CompletedProcess(argv,child.returncode,stdout,stderr)
                    assert result.returncode==0,stderr
                    receipt,=[json.loads(l.removeprefix("LEAN_PR_CACHE ")) for l in stdout.splitlines() if l.startswith("LEAN_PR_CACHE ") and '"adopted"' in l]
                    assert receipt["actual_merge"]==case.actual_merge and receipt["artifact"]==81
                    assert Path(env["GITHUB_OUTPUT"]).read_text()=="adopted=false\nadopted=true\n"
                    receipts.append({"status":receipt["status"],"artifact":receipt["artifact"],"actual_merge":receipt["actual_merge"]})
                race.extend(receipts)
            return result
        exercise(case,command,directory,server,observations,compete)
        case.adopt()
        final=observations[-1]["state"]
        assert final["marker"]["merged"] and final["marker"]["artifact"]==81
        assert not list((case.root/".lake").glob(".adopt-*"))
        return dict(write_failure=dict(exit=failed["exit"],prior_files=before,rolled_back=True),
                    concurrent=dict(children=race,files=final["files"],marker=final["marker"]))
    finally:
        case.tearDown()


def run():
    binary=os.environ.get("ADOPTION_BINARY")
    if binary:
        binary=Path(binary).resolve(strict=True)
        assert os.access(binary,os.X_OK)
    os.environ.update(GIT_AUTHOR_DATE="2026-01-01T00:00:00Z",GIT_COMMITTER_DATE="2026-01-01T00:00:00Z",PYTHONDONTWRITEBYTECODE="1")
    output_dir=Path(os.environ.get("ADOPTION_RESULTS_DIR", AREA)).resolve()
    output_dir.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output_dir) as tmp:
        directory=Path(tmp)
        original=checkout(directory)
        (directory/"bin").mkdir()
        (directory/"bin/python3").symlink_to(sys.executable)
        (directory/"bin/gh").write_text(GH)
        (directory/"bin/gh").chmod(0o755)
        (directory/"fixture-restore.py").write_text(RESTORE)
        sys.path.insert(0,str(directory/FIXTURES))
        from pr_cache_contract import PrCacheContracts
        assert digest((directory/FIXTURES/"pr_cache_contract.py").read_bytes())==TESTS_DIGEST
        assert sum(name.startswith("test_") for name in dir(PrCacheContracts))==46
        command=[binary,"adopt-preparation"] if binary else [sys.executable,"-B",original,"adopt","--repository"]
        rows={}
        with socketserver.TCPServer(("127.0.0.1",0),ApiHandler) as server:
            server.errors=[]
            thread=threading.Thread(target=server.serve_forever,daemon=True)
            thread.start()
            try:
                for name in CASES:
                    test=PrCacheContracts("test_"+name)
                    test.setUp()
                    try:
                        rows[name]=[]
                        exercise(test,command,directory,server,rows[name])
                        getattr(test,"test_"+name)()
                        if name=="source_pr_can_revoke_opt_in_during_download":
                            # Use the released fixture's scripted PR reads at both sides of the transfer.
                            for status,code,body,headers in [
                                (b"503 Service Unavailable",1,b"{}",b""),
                                (b"429 Too Many Requests",1,b"{}",b""),
                                (b"403 Forbidden",1,b"{}",b"X-Ratelimit-Remaining: 0\r\n"),
                                (b"200 OK",0,b'{"labels":[',b""),
                            ]:
                                for failed_read in (1,2):
                                    stalled=test.scripted_pr_read(failed_read,status,body,code,headers=headers)
                                    out=directory/"isolated-opt-in-output"
                                    out.unlink(missing_ok=True)
                                    result,download=test.adopt(env=dict(test.env,GITHUB_OUTPUT=str(out)),require_pr_opt_in=True,pr_read=stalled)
                                    assert result["status"]=="miss" and out.read_text()=="adopted=false\n"
                                    assert stalled.call_count==failed_read and download.call_count==failed_read-1
                                    assert not (test.root/".lake").exists()

                        print(name,len(rows[name]),flush=True)
                    finally:
                        test.tearDown()
                transactions=transaction_cases(PrCacheContracts,command,directory,server) if binary else None
            finally:
                server.shutdown()
                thread.join()
        records=dict(source=SOURCE,tree=HOST_TREE,fixture_sha256=TESTS_DIGEST,
                     canonical_cases=46,program_sha256=digest((binary or original).read_bytes()),cases=rows)
    if transactions:
        expected=rows["merge_activates_at_actual_event_checkout_without_second_publisher"][0]["state"]
        assert transactions["concurrent"]["files"]==expected["files"] and transactions["concurrent"]["marker"]==expected["marker"]
        records["transactions"]=transactions
    output=output_dir/("adoption-candidate-comparison.json" if binary else "adoption-historical-comparison.json")
    if binary:
        baseline=json.loads((output_dir/"adoption-historical-comparison.json").read_bytes())
        for name,result in rows.items():
            assert result==baseline["cases"][name],name
        assert records["fixture_sha256"]==baseline["fixture_sha256"]
    tmp=output.with_suffix(".tmp")
    tmp.write_text(json.dumps(records,indent=2,sort_keys=True)+"\n")
    tmp.replace(output)
    print(output,sum(len(v) for v in rows.values()))


if __name__=="__main__":
    run()
