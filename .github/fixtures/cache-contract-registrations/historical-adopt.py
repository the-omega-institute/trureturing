"""Exercise the real adoption Action against the original merge fixture and the issued compiler."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

import platform
import base64
import tomllib
fixture_dir=Path(__file__).resolve().parent
spec=json.loads((fixture_dir/"pack-host.json").read_bytes())
subject=Path.cwd().resolve()
history=subject.parent/"history"
out=Path(os.environ["RUNNER_TEMP"])/"cache-contract-registrations"
out.mkdir(exist_ok=True)
def run(*args,cwd=subject):
    return subprocess.check_output(args,cwd=cwd,text=True).strip()
assert run("git","rev-parse","HEAD")==spec["base"]
source=run("git","rev-parse","HEAD",cwd=history)
assert source==spec["source"]
node=Path(run("mise","where","node@24.23.0"))/"bin/node"
assert run(node,"--version")=="v24.23.0"
profile=Path("Meta/actions-shard-identity/mise.toml")
base_tree=run("git","write-tree")
def apply(name,tree):
    data=base64.b64decode((fixture_dir/name).read_bytes(),validate=True)
    subprocess.run(["git","apply","--index","-"],cwd=subject,input=data,check=True)
    assert run("git","write-tree")==tree
fixture="tools/tests/StrataLint.ScriptTests/Fixtures"
registry=history/"Meta/ci-cache-paths.json"
registry.parent.mkdir(exist_ok=True)
registry.write_bytes((subject/"Meta/ci-cache-paths.json").read_bytes())
sys.path.insert(0,str(history/fixture))
from pr_cache_contract import PrCacheContracts
with TemporaryDirectory() as temporary:
    case = PrCacheContracts()
    case.setUp()
    try:
        case.preparation()
        case.merged()
        # Collect the archived test's transport calls with its prepared ZIP and merge state.
        result, _ = case.adopt()
        assert result["status"] == "adopted" and result["actual_merge"] == case.actual_merge
        responses = {path:case.api(case.identity["repository"], path) for path in set(p for p,_ in case.calls)}
        root = case.root
        (root/"responses.json").write_text(json.dumps(responses))
        action = Path(".github/actions/lean-cache-shards")
        (root/action).mkdir(parents=True)
        for name in ("action.yml","run.mjs","package.json","package-lock.json"):
            (root/action/name).write_bytes((subject/action/name).read_bytes())
        shutil.copytree(history/"tools/scripts",root/"tools/scripts")
        bins = root/"fixture-bin"
        bins.mkdir()
        (bins/"python3").symlink_to(sys.executable)
        gh = bins/"gh"
        gh.write_text("""#!/usr/bin/env python3
import json, sys
from pathlib import Path
root=Path(__file__).resolve().parent.parent
args=sys.argv[1:]
assert args[0]=='api' and args[1].startswith('repos/owner/repository/')
path=args[1].removeprefix('repos/owner/repository/')
with (root/'api-calls').open('a') as stream:stream.write(path+'\\n')
if path=='actions/artifacts/81/zip':
    sys.stdout.buffer.write((root/'preparation.zip').read_bytes())
else:
    data=json.loads((root/'responses.json').read_bytes())[path]
    if '--include' in args:sys.stdout.buffer.write(b'HTTP/2.0 200 OK\\r\\n\\r\\n')
    sys.stdout.buffer.write(json.dumps(data).encode())
""")
        gh.chmod(0o755)
        env = dict(case.env,PATH=str(bins)+os.pathsep+case.env["PATH"],GITHUB_WORKSPACE=str(root),
                   RUNNER_TEMP=str(temporary),INPUT_OPERATION="adopt-preparation",PYTHONDONTWRITEBYTECODE="1")
        script = root/"tools/scripts/worktree/lean_pr_cache.py"
        for key, fallback in (("MISE_DATA_DIR",Path.home()/".local/share/mise"),("MISE_CACHE_DIR",Path.home()/".cache/mise"),("MISE_STATE_DIR",Path.home()/".local/state/mise")):
            env[key]=os.environ.get(key,str(fallback))
        env["MISE_TRUSTED_CONFIG_PATHS"]=str(root)
        original = script.read_bytes()
        assert sha256(original).hexdigest()==spec["script_sha256"]
        record = root/"build/lean-cache/pr-adopted.json"
        reference=None
        records={}
        scripts=root/"tools/scripts"
        def script_inventory():
            return {p.relative_to(scripts).as_posix():sha256(p.read_bytes()).hexdigest()
                    for p in scripts.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
        retained=script_inventory()
        del retained["worktree/lean_pr_cache.py"]
        for name,patch,want in [("historical",None,base_tree),("selected","pack-selected.b64",spec["selected_tree"]),
                                ("withdraw-script",None,spec["selected_tree"]),("rollback","pack-rollback.b64",spec["rollback_tree"]),
                                ("restored","pack-restore.b64",spec["selected_tree"])]:
            if patch:apply(patch,want)
            assert run("git","write-tree")==want
            if name=="withdraw-script": script.unlink()
            expected=retained|({"worktree/lean_pr_cache.py":spec["script_sha256"]} if name in ("historical","selected") else {})
            assert script_inventory()==expected
            (root/action/"run.mjs").write_bytes((subject/action/"run.mjs").read_bytes())
            cfg=root/profile
            cfg.parent.mkdir(parents=True,exist_ok=True)
            cfg.write_bytes((subject/profile).read_bytes())
            shutil.rmtree(root/".lake",ignore_errors=True)
            calls=root/"api-calls"
            calls.unlink(missing_ok=True)
            record.write_text('{"prior":true}\n')
            for key in ("GITHUB_OUTPUT","GITHUB_ENV"):Path(env[key]).write_bytes(b"")
            proc=subprocess.run([node,root/action/"run.mjs"],cwd=root,env=env,capture_output=True,text=True,timeout=180)
            log=(out/(name+".log"))
            log.write_text(proc.stdout+proc.stderr)
            version=tomllib.loads(cfg.read_text())["tools"]["http:trureturing-compiler-cache"]["version"]
            if name=="rollback":
                assert proc.returncode==1 and "usage: trureturing-compiler-publication" in proc.stderr,proc.stderr
                assert json.loads(record.read_bytes())=={"prior":True} and not (root/".lake").exists()
                assert not calls.exists() and not Path(env["GITHUB_OUTPUT"]).read_bytes()
            else:
                assert proc.returncode==0,(name,proc.stdout,proc.stderr)
                rows=[json.loads(line.split(" ",1)[1]) for line in proc.stdout.splitlines() if line.startswith("LEAN_PR_CACHE ")]
                accepted,=[r for r in rows if r["status"]=="adopted"]
                assert accepted["artifact"]==81 and accepted["actual_merge"]==case.actual_merge
                assert accepted["downloaded_bytes"]==(root/"preparation.zip").stat().st_size
                for field in ("download_seconds","unpack_seconds"):
                    assert accepted.pop(field)>=0
                assert Path(env["GITHUB_OUTPUT"]).read_text()=="adopted=false\nadopted=true\n"
                assert Path(env["GITHUB_ENV"]).read_text()=="STRATALINT_ACTIONS_CACHE_SEEDED=0\n"
                alias=root/".lake/build/lib/alias"
                assert alias.is_symlink() and alias.read_bytes()==b"native"
                assert (root/".lake/packages/mathlib/scripts/bench/size/run").stat().st_mode&0o777==0o755
                assert subprocess.run([root/".lake/build/bin/audit"]).returncode==0
                assert not (root/".lake/build/unregistered.txt").exists()
                marker=json.loads(record.read_bytes())
                assert marker["checkout"]==case.actual_merge and marker["merged"] and marker["artifact"]==81
                observed=calls.read_text().splitlines()
                assert observed.count("actions/artifacts/81/zip")==1
                members={str(f.relative_to(root)):{"link":os.readlink(f)} if f.is_symlink() else
                         {"sha256":sha256(f.read_bytes()).hexdigest(),"mode":f.stat().st_mode&0o777}
                         for f in (root/".lake").rglob("*") if f.is_symlink() or f.is_file()}
                result=dict(receipts=rows,marker=marker,calls=observed,members=members)
                if reference is None:reference=result
                else:assert reference==result,name
            records[name]=dict(tree=want,version=version,exit=proc.returncode,legacy_script=script.exists(),
                               log_sha256=sha256(log.read_bytes()).hexdigest())
        (out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states={},observations=records,base=spec["base"],
                    source=source,reference=reference,retained_fixture_scripts=retained),indent=2)+"\n")
    finally:case.tearDown()
