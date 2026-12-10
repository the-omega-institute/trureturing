"""Exercise pack-preparation with the actual shard layout and native tar codec on a small Git workspace."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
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
with TemporaryDirectory() as directory:
    tmp=Path(directory)
    fixture="tools/tests/StrataLint.ScriptTests/Fixtures"
    # The historical fixture resolves its registry relative to its own checkout.
    fixture_registry=history/"Meta/ci-cache-paths.json"
    fixture_registry.parent.mkdir(exist_ok=True)
    fixture_registry.write_bytes((subject/"Meta/ci-cache-paths.json").read_bytes())
    sys.path.insert(0,str(history/fixture))
    from pr_cache_contract import PrCacheContracts, producer, shards
    from lean_artifact_inventory import Module
    case=PrCacheContracts()
    case.setUp()
    try:
        space=case.root
        shutil.copytree(history/"tools/scripts",space/"tools/scripts")
        for owner,build in (("Reg","../.lake/build/reg"),("tools/lean-inspector-reg","../../.lake/build/lean-inspector/reg"),("tools/lean-inspector-interface","../../.lake/build/interface")):
            target=space/owner
            target.mkdir(parents=True,exist_ok=True)
            (target/"lakefile.toml").write_text('name = "fixture"\nbuildDir = "'+build+'"\n')
        module=Module("fixture",Path("D5/Fixture.lean"),Path())
        src=space/module.source
        src.parent.mkdir()
        src.write_text("def fixture := 1\n")
        manifest=json.loads((subject/"lean-report-inputs.json").read_bytes())
        manifest["report_modules"]=dict(include=[dict(pattern="D5/Fixture.lean",optional=False)],exclude=[])
        def inputs(*paths):
            return dict(include=[dict(pattern=path,optional=False) for path in paths],exclude=[])
        manifest["config_inputs"]=inputs("lean-toolchain","lakefile.toml","lake-manifest.json")
        manifest["inspector_sources"]=inputs("tools/scripts/report/lean-report-selection.py")
        manifest["dependency_sources"]=inputs("D5/Fixture.lean")
        manifest["producer_scopes"]={"lean-report":inputs("lean-report-inputs.json","tools/scripts/report/lean-report-selection.py"),"scribe-content":inputs()}
        (space/"lean-report-inputs.json").write_text(json.dumps(manifest))
        case.git("add","D5/Fixture.lean","lean-report-inputs.json","tools/scripts/report/lean-report-selection.py")
        case.dependency_files()
        required=shards.required_compiler_paths("D5.Fixture",module)|{"lean-inspector/modules/D5.Fixture.zip"}
        for entry in required:
            path=space/shards.PROJECT_BUILD/entry
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(str(entry))
        action=Path(".github/actions/lean-cache-shards")
        (space/action).mkdir(parents=True)
        for name in ("run.mjs","action.yml","package.json","package-lock.json"):
            (space/action/name).write_bytes((subject/action/name).read_bytes())
        identity=case.identity
        env=case.runtime()|dict(GITHUB_WORKSPACE=str(space),RUNNER_TEMP=str(tmp),
            INPUT_OPERATION="pack-preparation",INPUT_ANCHOR=identity["base"],GITHUB_REF_PROTECTED="true",
            STRATALINT_CACHE_PR_SOURCE_VALIDATED="true",STRATALINT_CACHE_SOURCE_REF="refs/pull/12/merge",
            STRATALINT_CACHE_SOURCE_COMMIT=identity["merge"],STRATALINT_CACHE_CHECKED_OUT_SHA=identity["merge"],
            STRATALINT_CACHE_TARGET_REF=identity["target_ref"],PYTHONDONTWRITEBYTECODE="1")
        case.build_work(env)
        case.run_with(lambda:producer.producer_context(space,identity,allow_merged=True),env=env)
        replies={path:case.api(identity["repository"],path) for path in {p for p,_ in case.calls}}
        (space/"replies.json").write_text(json.dumps(replies))
        bins=tmp/"bin";bins.mkdir()
        (bins/"python3").symlink_to(sys.executable)
        assert (space/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.33.0"
        lean=os.environ["QUALIFIED_LEAN"]
        (bins/"lean").symlink_to(lean)
        gh=bins/"gh"
        gh.write_text("""#!/usr/bin/env python3
from pathlib import Path
import json, os, sys
space = Path(os.environ["GITHUB_WORKSPACE"])
args = sys.argv[1:]
if args[:2] == ["api", "--paginate"]:
    assert "repos/owner/repository/actions/caches" in args
    print((space/"cache-row.json").read_text())
else:
    assert len(args) == 2 and args[0] == "api" and args[1].startswith("repos/owner/repository/")
    replies = json.loads((space/"replies.json").read_bytes())
    print(json.dumps(replies[args[1].removeprefix("repos/owner/repository/")]))
""")
        gh.chmod(0o755)
        # The optional prior-cache lookup is unavailable in this fixture.
        (bins/"npm").symlink_to("/usr/bin/false")
        env["PATH"]=str(bins)+os.pathsep+env["PATH"]
        # Keep the fixture's temporary HOME and use the runner's pinned mise
        # installation and its public Release cache on the actual Action route.
        for key, fallback in (("MISE_DATA_DIR",Path.home()/".local/share/mise"),("MISE_CACHE_DIR",Path.home()/".cache/mise"),("MISE_STATE_DIR",Path.home()/".local/state/mise")):
            env[key]=os.environ.get(key,str(fallback))
        env["MISE_TRUSTED_CONFIG_PATHS"]=str(space)
        # npm is intentionally offline. The prior-layout lookup is optional.
        # Supply a prior index at the Actions client boundary. Its producer,
        # shard identity and restore selection still use the production routes.
        warm_tools=tmp/"fixture-client"
        warm_tools.mkdir()
        installer=warm_tools/"npm"
        installer.write_text("""#!/usr/bin/env python3
from pathlib import Path
import sys
assert sys.argv[1:] == ["ci","--ignore-scripts","--omit=dev","--no-audit","--no-fund"]
module=Path("node_modules/@actions/cache")
lib=module/"lib"
(lib/"internal").mkdir(parents=True)
(module/"package.json").write_text('{"type":"commonjs"}')
(lib/"internal/cacheUtils.js").write_text("exports.getCompressionMethod=()=>'gzip'; exports.getCacheVersion=()=>'fixture-version';")
(lib/"cache.js").write_text('''const fs = require("node:fs");
const path = require("node:path");
exports.restoreCache = ([target], key) => {
  const root = process.env.GITHUB_WORKSPACE;
  fs.mkdirSync(path.dirname(target), {recursive: true});
  fs.copyFileSync(path.join(root, "prior-layout.json"), target);
  fs.writeFileSync(path.join(root, "restore-called"), key);
  return key;
};
''')
""")
        installer.chmod(0o755)
        env.pop("GH_TOKEN",None)
        env.pop("GITHUB_BASE_REF",None)
        reference=None
        records={}
        def members(path):
            with tarfile.open(path) as arc:
                return {item.name:[item.type.hex(),item.mode,item.linkname,sha256(arc.extractfile(item).read()).hexdigest() if item.isfile() else None] for item in arc.getmembers()}
        scripts = space/"tools/scripts"
        legacy = scripts/"worktree/lean_pr_cache.py"
        def script_inventory():
            return {p.relative_to(scripts).as_posix():sha256(p.read_bytes()).hexdigest()
                    for p in scripts.rglob("*") if p.is_file() and "__pycache__" not in p.parts}
        original_scripts = script_inventory()
        retained_scripts = dict(original_scripts)
        del retained_scripts["worktree/lean_pr_cache.py"]
        for name,patch,want in [("historical",None,base_tree),("selected","pack-selected.b64",spec["selected_tree"]),
                                ("withdraw-script",None,spec["selected_tree"]),("rollback","pack-rollback.b64",spec["rollback_tree"]),
                                ("restored","pack-restore.b64",spec["selected_tree"])]:
            if patch:apply(patch,want)
            assert run("git","write-tree")==want
            (space/action/"run.mjs").write_bytes((subject/action/"run.mjs").read_bytes())
            cfg=space/profile
            cfg.parent.mkdir(parents=True,exist_ok=True)
            cfg.write_bytes((subject/profile).read_bytes())
            if name=="withdraw-script":
                legacy.unlink()
            present = legacy.exists()
            assert script_inventory() == (original_scripts if present else retained_scripts)
            assert present == (name in ("historical", "selected"))
            shutil.rmtree(tmp/"pr-preparation",ignore_errors=True)
            Path(env["GITHUB_OUTPUT"]).write_text("")
            proc=subprocess.run([node,space/action/"run.mjs"],cwd=space,env=env,capture_output=True,text=True,timeout=180)
            (out/(name+".log")).write_text(proc.stdout+proc.stderr)
            version=tomllib.loads(cfg.read_text())["tools"]["http:trureturing-compiler-cache"]["version"]
            if name=="rollback":
                assert proc.returncode and not (tmp/"pr-preparation/preparation.json").exists(),(proc.stdout,proc.stderr)
                assert "pack-preparation" in (proc.stdout+proc.stderr)
            else:
                assert proc.returncode==0,(proc.stdout,proc.stderr)
                bundle=tmp/"pr-preparation"
                idx=json.loads((bundle/"project.json").read_bytes())
                paths={group:members(bundle/"shards"/(digest+".tar.gz")) for group,digest in idx["entries"].items()}
                native=members(bundle/"native.tar.gz")
                raw=json.loads((bundle/"preparation.json").read_bytes())
                rows=[json.loads(line.split(" ",1)[1]) for line in proc.stdout.splitlines() if line.startswith("LEAN_PR_CACHE ")]
                assert len(rows)==1 and rows[0]["status"]=="packed" and rows[0]["source"]==identity and rows[0]["runtime"]==raw["runtime"]
                assert set(str(x) for x in required)==set(idx["required"][next(iter(idx["layout"]))])
                assert native[".lake/packages/mathlib/scripts/bench/size/run"][1] & 0o111
                fact=dict(native=native,payloads=paths,index={k:v for k,v in idx.items() if k!="entries"},preparation=raw,outputs=Path(env["GITHUB_OUTPUT"]).read_text())
                if reference is None:reference=fact
                else:assert fact==reference,(name,fact,reference)
                previous=space/"prior-layout.json"
                previous.write_bytes((bundle/"project.json").read_bytes())
                owner=idx["owner"]
                key=shards.index_addresses(idx["binding"])["snapshot_prefix"]+owner["run"]+"-"+owner["attempt"]
                (space/"cache-row.json").write_text(json.dumps(dict(key=key,ref=owner["ref"],version="fixture-version")))
                called=space/"restore-called"
                called.unlink(missing_ok=True)
                shutil.rmtree(bundle)
                Path(env["GITHUB_OUTPUT"]).write_text("")
                warm_env=env|dict(PATH=str(warm_tools)+os.pathsep+env["PATH"],GH_TOKEN="fixture")
                warm=subprocess.run([node,space/action/"run.mjs"],cwd=space,env=warm_env,capture_output=True,text=True,timeout=180)
                (out/(name+"-prior.log")).write_text(warm.stdout+warm.stderr)
                assert warm.returncode==0 and called.is_file() and called.read_text()==key,(warm.stdout,warm.stderr)
                assert not any(t in warm.stdout for t in ("prior layout unavailable", "inventory unavailable"))
                assert (space/"build/lean-cache/shards/index.json").read_bytes()==previous.read_bytes()
                warm_index=json.loads((bundle/"project.json").read_bytes())
                assert {k:v for k,v in warm_index.items() if k!="entries"}==fact["index"]
                assert {k:members(bundle/"shards"/(v+".tar.gz")) for k,v in warm_index["entries"].items()}==paths
                assert members(bundle/"native.tar.gz")==native and json.loads((bundle/"preparation.json").read_bytes())==raw
                assert Path(env["GITHUB_OUTPUT"]).read_text()==fact["outputs"]
            records[name]=dict(tree=want,version=version,exit=proc.returncode,legacy_script=present,prior_layout=name!="rollback",
                               log_sha256=sha256((out/(name+".log")).read_bytes()).hexdigest())
        (out/"accepted.json").write_text(json.dumps(dict(arch=platform.machine(),states={},observations=records,base=spec["base"],source=source,reference=reference,
                                                     retained_fixture_scripts=retained_scripts),indent=2)+"\n")
    finally:case.tearDown()
