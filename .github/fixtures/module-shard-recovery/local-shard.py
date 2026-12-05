"""Replay exact staged module installation and Lake verification on a tiny local Release."""
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import zipfile
import os
from pathlib import Path
import shutil
import ssl
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from threading import Thread

out = Path(__file__).resolve().parent
payload = out / "payload"
worktree = payload / "tools/scripts/worktree"
runtime = payload / "trureturing-compiled-judge-runtime"
sys.path.insert(0, str(worktree))
import lean_module_cache as cache
import lean_module_remote as remote
from lean_module_shards import inspector_publication, pack_shard, report_paths

def sha(data):
    return hashlib.sha256(data).hexdigest()

def shell(name, args, cwd, env, expected=0):
    child = sp.run(args, cwd=cwd, env=env, capture_output=True, timeout=30)
    (out / ("shard-" + name + ".log")).write_bytes(child.stdout + child.stderr)
    assert child.returncode == expected, (name, child.returncode, child.stdout, child.stderr)
    return child.stdout

def put(root, path, data, mode=0o644):
    file = root / path
    file.parent.mkdir(parents=True, exist_ok=True)
    file.write_text(data)
    file.chmod(mode)
    return file

def fixture(work):
    host = work / "host"
    host.mkdir()
    env = dict(os.environ)
    env["PATH"] = os.pathsep.join((str(work / "bin"), str(Path(env["ELAN_TEST_BIN"]).resolve()), env["PATH"]))
    env.pop("ELAN_TEST_BIN")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["GITHUB_OUTPUT"] = str(work / "outputs")
    env["RUNNER_TEMP"] = str(work)
    env["STRATALINT_CACHE_WRITES"] = "false"
    env["LAKE_CACHE_DIR"] = str(work / "lake-cache")
    env["STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS"] = "12"
    env["GH_TOKEN"] = "local-fixture"
    for name in ("ELAN_TOOLCHAIN","LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_OPTS"):
        env.pop(name,None)
        os.environ.pop(name,None)
    put(work,"bin/node","#!/bin/sh\n[ \"$2\" = module-get ] && exit 4\nexit 88\n",0o755)
    env["TRURETURING_INTERFACE_INVENTORY"] = str(put(work,"bin/inventory","#!/bin/sh\n"
        "printf '%s\\n' '{\"source_dir\":\"tools/interface\",\"sources\":[],\"build\":\"lean-inspector/interface\",\"config_dir\":\"tools/interface\"}'\n",0o755))
    env["TRURETURING_REG_MANIFEST"] = env["TRURETURING_INTERFACE_INVENTORY"]
    put(host,".config/mise/conf.d/reg-interface.toml","")
    put(host,"Reg/lakefile.toml",'name = "reg"\nbuildDir = "../.lake/build/reg"\n')
    put(host,"tools/lean-inspector-reg/lakefile.toml",'name = "regInspector"\nbuildDir = "../../.lake/build/lean-inspector/reg"\n')
    put(host,"tools/interface/lakefile.toml",'name = "leanInspectorInterface"\n')
    put(host,"lean-toolchain","leanprover/lean4:v4.35.0\n")
    put(host,".gitignore","/.lake/\n/tools/\n/build/\n")
    put(host,"D5/Base.lean","def inputValue : Nat := 4\n")
    put(host,"D5/Witness.lean","import D5.Base\ntheorem shardWitness : inputValue = 4 := rfl\n")
    empty = {"include": [], "exclude": []}
    loader = Path("tools/scripts/report/lean-report-selection.py")
    (host/loader).parent.mkdir(parents=True)
    shutil.copyfile(payload/loader,host/loader)
    producer = {"include":[{"pattern":str(name),"optional":False}
                           for name in ("lean-report-inputs.json",loader)],"exclude":[]}
    declaration = {"schema_version": 1, "report_modules":{"include":[{"pattern":"D5/Witness.lean","optional":False}],"exclude":[]},
                   "inspector_sources":empty, "config_inputs":empty,
                   "producer_scopes":{"lean-report":producer,"scribe-content":empty}}
    put(host,"lean-report-inputs.json",json.dumps(declaration))
    put(host,"mathlib/lakefile.toml",'name = "mathlib"\n')
    put(host,"lakefile.toml",'''name = "trureturing"

[[require]]
name = "mathlib"
path = "mathlib"

[[lean_lib]]
name = "D5"
globs = ["D5.+"]
''')
    shell("lake-update",["lake","update"],host,env)
    manifest = host / "lake-manifest.json"
    lock = json.loads(manifest.read_text())
    row, = lock["packages"]
    row.update(rev="56a005855ea17e0b0958f73ec801ae140b0a1679", inputRev="v4.35.0")
    manifest.write_text(json.dumps(lock)+"\n")
    shell("lake-build",["lake","build","+D5.Witness:olean"],host,env)
    git = ["git", "-c", "user.name=Shard Fixture", "-c", "user.email=fixture@example.invalid"]
    shell("git-init",[*git,"init","-q"],host,env)
    shell("git-add",[*git,"add","."],host,env)
    shell("git-commit",[*git,"commit","-qm","Local shard source"],host,env)
    sys.path.insert(0, str(payload/"tools/lean-inspector"))
    source = shell("git-identity",[*git,"rev-parse","HEAD"],host,env).decode().strip()
    version = "lean-modules-" + source
    shell("git-tag",[*git,"tag",version,source],host,env)
    shell("git-tag-report",[*git,"tag",version+"-report",source],host,env)
    put(work,"bin/gh","#!/bin/sh\n"
        '[ "$1" = api ] && [ "$2" = repos/the-omega-institute/trureturing/branches/dev ] || exit 89\n'
        "printf '%s\\n' '" + json.dumps({"protected":True,"commit":{"sha":source}}) + "'\n",0o755)
    env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="url."+host.as_uri()+".insteadOf",
               GIT_CONFIG_VALUE_0="https://github.com/the-omega-institute/trureturing.git")
    os.environ["TRURETURING_INTERFACE_INVENTORY"] = env["TRURETURING_INTERFACE_INVENTORY"]
    target = "D5.Witness"
    modules, targets = cache.checkout_targets(host,kind="compiler",requested=[target])
    name = target
    members = ["D5.Base", target]
    fingerprint = cache.shard_fingerprint(row["rev"], targets, members, "compiler")
    asset = f"compiler-shard-{fingerprint}.tar.gz"
    path = work / asset
    archive = pack_shard(host,modules,members,path,fingerprint,kind="compiler")
    descriptor = archive[0] if isinstance(archive,tuple) else archive
    index = {"schema":"lean-module-shards-v1","source":source,"version":version,
             "mathlib":row["rev"],"kind":"compiler","compiler_imports_verified":1,
             "targets":{module:dict(targets[module], shard=name) for module in members},
             "shards":{name:dict(descriptor, version=version, fingerprint=fingerprint,asset=asset,key=asset)}}
    index_bytes = json.dumps(index,separators=(",",":")).encode()
    shard_bytes = path.read_bytes()
    products = {str(p.relative_to(host)):sha(p.read_bytes()) for p in (host/".lake/build").rglob("*") if p.is_file()}
    reports = make_report(work,host,env,version,target,index)
    shutil.rmtree(host / ".lake/build")
    return host, env, version, target, index_bytes, asset, shard_bytes, products, reports

def prepared_report_workspace(host, env):
    from contextlib import contextmanager
    from report_workspace import PreparedWorkspace
    helper = payload / "tools/lean-inspector/ReportWorkspace.lean"

    @contextmanager
    def open_workspace():
        sysroot = Path(sp.check_output(["lean", "--print-prefix"], cwd=host, env=env, text=True).strip())
        library, = (sysroot/"lib/lean").glob("libLake_shared.*")
        with sp.Popen(["lean", "--load-dynlib="+str(library), "--run", helper, host, sysroot], cwd=host, env=env,
                      stdin=sp.PIPE, stdout=sp.PIPE, text=True) as child:
            try:
                ws = PreparedWorkspace(child)
                # The compiler-only fixture has neither an Inspector executable
                # nor an input-discovery executable. An exact empty projection
                # receipt supplies the classification for the observed module.
                ws.discovery = helper
                expected = sha(helper.read_bytes())
                def check_reader():
                    assert sha(helper.read_bytes()) == expected
                ws.verify_programs = check_reader
                yield ws
            finally:
                child.stdin.close()
    return open_workspace()

def report_prepare(host, name, workspace):
    import materials
    import native
    from independent import module_inputs
    from projection_cache import ALGORITHM, NIL, input_hash
    from report_trace import ReportTraces

    projection = dict(schema="stratalint-judge-input-projection-v1", module=name, inputs=[])
    base = native.state(host)
    fmt = base/"report-format"
    fmt.parent.mkdir(parents=True, exist_ok=True)
    fmt.write_text(inspector_publication().selection.REPORT_FORMAT+"\n")
    scope = {"modules":[{"module":name,"source_path":"D5/Witness.lean"}]}
    module, = module_inputs(host,scope,[])
    traces = ReportTraces(host,workspace)
    algorithm = put(host,"build/fixture-algorithm",ALGORITHM)
    traces.prepare([name],files=[fmt,module.source,module.utility,algorithm])
    dep_hash = input_hash([["<nil>",NIL],traces.export_input(name),["<hash>",traces.file_hash(algorithm)]])
    data = materials.canonical_json(projection)
    file = put(base,f"judge-inputs/{name}.json",data.decode())
    put(file.parent,file.with_suffix(".projection-receipt.json").name,json.dumps(dict(algorithm=ALGORITHM,
        module=name,compiler_inputs=dep_hash,discovery_sha256=sha(workspace.discovery.read_bytes()),
        projection_sha256=sha(data))))
    return module, traces, fmt, scope

def make_report(work, host, env, version, name, compiler):
    # Generate the canonical ZIP and Lake trace using the pinned publisher's
    # archive writer and the same Lake artifact primitive as the report facet.
    import io
    from dataclasses import replace
    from lean_generation_facets import module_report_targets
    public = inspector_publication()
    source = "D5/Witness.lean"
    modules, targets = cache.checkout_targets(host,kind="compiler",requested=[name])
    reported = module_report_targets(targets, {name:source}, {})[name]
    body = dict(module=name, source_path=source, source_sha256="sha256:"+sha((host/source).read_bytes()),
                imports=["D5.Base"])
    material = b"inputValue = 4"
    type_id, statement_id = public.materials.material_identities(io.BytesIO(material), source, "theorem", "shardWitness")
    body["declarations"] = [dict(axioms=[],include_in_statement=True,kind="theorem",name="shardWitness",
                                 name_key="shardWitness",statement_id=statement_id,type_sha256=type_id)]
    report = work / public.RAW
    report.write_bytes(public.materials.canonical_json(dict(modules=[body],schema=public.materials.REPORT_SCHEMA)))
    with zipfile.ZipFile(public.member(report,".materials.zip"),"w") as materials:
        materials.writestr("sha256/"+type_id[7:],material)
    public.write_origin(report,name,dict(inspector_executable_sha256="a"*64,producer_sources_sha256="b"*64),
                        dict(schema="stratalint-judge-input-projection-v1",module=name,inputs=[]))
    archive = host / "build" / "fixture-report.zip"
    archive.parent.mkdir(exist_ok=True)
    public.zip_files(archive,[(public.RAW+suffix,public.member(report,suffix)) for suffix in ("",".materials.zip",".provenance.json")])
    put(host, "build/reports.lean", r"""import Lake
open Lake DSL
package trureturing
lean_lib D5 where
  globs := #[.submodules `D5]
module_facet report (mod : Module) : System.FilePath := withCurrPackage mod.pkg do
  let input := mod.pkg.dir / "build" / "fixture-report.zip"
  let file := mod.pkg.buildDir / "lean-inspector/modules" / s!"{mod.name}.zip"
  let sources ← inputBinFile mod.leanFile
  let exports ← mod.exportInfo.fetch
  let zip ← inputBinFile input
  (Job.nil.mix sources |>.add exports |>.add zip).mapM fun _ => do
    let info ← exports.await
    addTrace (info.allArtsTrace.mix info.legacyTransTrace)
    addTrace zip.getTrace
    let _ ← buildArtifactUnlessUpToDate file (do
      IO.FS.createDirAll file.parent.get!
      IO.FS.writeBinFile file (← IO.FS.readBinFile input)) (ext := "zip") (restore := true)
    return file
""")
    shell("report-build",["lake","-f","build/reports.lean","--no-cache","build","+"+name+":report"],host,env)
    version_report = version+"-report"
    published_key = compiler["shards"][name]["key"]+"-report"
    fingerprint = cache.shard_fingerprint(compiler["mathlib"],{name:reported},[name],"report")
    path = work / published_key
    with prepared_report_workspace(host,env) as workspace:
        module, traces, fmt, _ = report_prepare(host,name,workspace)
        doc = module.document(traces,fmt,traces.file_hash(module.archive))
        Path(str(module.archive)+".trace").write_bytes(public.materials.canonical_json(doc))
    descriptor = pack_shard(host,{name:replace(modules[name],report=True)},[name],path,fingerprint,kind="report")
    index = {"schema":cache.SCHEMA,"source":compiler["source"],"version":version_report,
             "mathlib":compiler["mathlib"],"kind":"report","compiler_version":version,
             "targets":{name:dict(reported,compiler_input=targets[name]["key"],shard=name)},
             "shards":{name:dict(descriptor,version=version_report,fingerprint=fingerprint,
                                 asset=published_key,key=published_key,artifact_kind="report")}}
    files = {str(file):sha((host/".lake/build"/file).read_bytes()) for file in report_paths(name)}
    return version_report, json.dumps(index,separators=(",",":")).encode(), published_key, path.read_bytes(), files

def serve(work, version, index, asset, shard, report):
    cert, key = work/"cert.pem", work/"key.pem"
    shell("tls",["openssl","req","-x509","-newkey","rsa:2048","-nodes","-days","1",
                 "-subj","/CN=api.github.com","-addext","subjectAltName=DNS:api.github.com,DNS:github.com",
                 "-keyout",key,"-out",cert],work,os.environ)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(cert,key)

    def metadata(name, data, ident):
        return dict(name=name,id=ident,size=len(data),state="uploaded",digest="sha256:"+sha(data))
    index_name = remote.CANDIDATE
    report_version, report_index, report_asset, report_shard, _ = report
    releases = {}
    objects = {}
    for tag, body, filename, data in ((version,index,asset,shard),(report_version,report_index,report_asset,report_shard)):
        published = dict(metadata(remote.INDEX,body,4),label=remote.VERIFIED_REPORT_INDEX if tag.endswith("-report") else remote.VERIFIED_INDEX)
        releases[tag] = json.dumps(dict(id=1,tag_name=tag,draft=False,prerelease=False,
                            assets=[metadata(index_name,body,2),metadata(filename,data,3),published])).encode()
        objects[tag] = {index_name:body,remote.INDEX:body,filename:data}
    requests = []
    controls = {"corrupt":False}
    class Handler(BaseHTTPRequestHandler):
        def log_message(self,*_):
            pass
        def do_CONNECT(self):
            assert self.path in {"api.github.com:443","github.com:443"}
            self.send_response(200)
            self.end_headers()
            self.wfile.flush()
            with context.wrap_socket(self.connection,server_side=True) as channel:
                self.rfile = channel.makefile("rb")
                self.wfile = channel.makefile("wb")
                self.handle_one_request()
                self.wfile.flush()
        def do_GET(self):
            requests.append(self.path)
            tag, _, filename = self.path.rpartition("/")
            if "/releases/tags/" in self.path and filename in releases:
                body = releases[filename]
            elif "/git/ref/tags/" in self.path and filename in releases:
                body = json.dumps({"object":{"type":"commit","sha":version.removeprefix("lean-modules-")}}).encode()
            elif (tag := tag.rsplit("/",1)[-1]) in objects and filename in objects[tag]:
                body = objects[tag][filename]
                if filename not in (index_name,remote.INDEX) and controls["corrupt"]:
                    body = bytes([body[0]^1])+body[1:]
            else:
                self.send_response(404)
                self.end_headers()
                return
            self.send_response(200)
            self.send_header("Content-Length",str(len(body)))
            self.end_headers()
            self.wfile.write(body)

    server = ThreadingHTTPServer(("127.0.0.1",0),Handler)
    return server, cert, requests, controls

with TemporaryDirectory(dir=out,prefix="real-stage-") as directory:
    work=Path(directory)
    host,env,version,target,index,asset,shard,products,report=fixture(work)
    server,cert,requests,controls=serve(work,version,index,asset,shard,report)
    thread=Thread(target=server.serve_forever,daemon=True)
    thread.start()
    proxy=f"http://127.0.0.1:{server.server_port}"
    env.update(HTTPS_PROXY=proxy,https_proxy=proxy,NO_PROXY="",no_proxy="",SSL_CERT_FILE=str(cert))
    runner = [runtime,"--host-root",host,"module-shard-recovery","restore"]
    artifact=".lake/build/lib/lean/D5/Witness.olean"
    scope = put(work, "verification compilers", target+"\nD5.Base\n")
    try:
        stdout=shell("restore",[*runner,"compiler","true",version,"targets-file",scope],host,env)
        receipt=json.loads(stdout.splitlines()[-1])
        assert receipt["restored"]==receipt["requested"]==2, receipt
        assert (work / "outputs").read_text() == "candidate_sha256="+sha(index)+"\n"
        assert sha((host/artifact).read_bytes())==products[artifact]
        shell("lake-no-build",["lake","--no-build","build","+D5.Witness:olean"],host,env)
        assert sha((host/artifact).read_bytes())==products[artifact]
        shutil.rmtree(host / ".lake/build")
        rollback_args = ["--host-root",host,"module-shard-recovery","restore",
                         "compiler","true",version,"targets-file",scope]
        shell("prior-runtime", [env["SHARD_ROLLBACK_BINARY"],*rollback_args],host,env,expected=2)
        assert not (host/artifact).exists()
        restored = shell("restored-runtime", [runtime,*rollback_args],host,env)
        restored = json.loads(restored.splitlines()[-1])
        assert restored == receipt and sha((host/artifact).read_bytes()) == products[artifact]
        rollback = {"prior_exit":2, "restored":restored["restored"],
                    "compiler_restored":restored["compiler_restored"],"same_olean":True}
        shutil.rmtree(host / ".lake/build")
        shell("exact-miss",[*runner,"compiler","true","lean-modules-"+"0"*40,"targets",target],host,env,expected=3)
        controls["corrupt"] = True
        shell("corrupt",[*runner,"compiler","true",version,"targets",target],host,env,expected=1)
        assert not (host/artifact).exists()
        controls["corrupt"] = False
        published = shell("exact-published",[*runner,"compiler","false",version,"targets-file",scope],host,env)
        published_receipt = json.loads(published.splitlines()[-1])
        assert published_receipt==receipt, published_receipt
        assert sha((host/artifact).read_bytes())==products[artifact]
        report_receipts = {}
        report_version, report_index, _, _, report_files = report
        utility = shell("utility", [runtime,"--host-root",host,"module-shard-recovery","utility-inputs",target],host,env)
        assert set(json.loads(utility)) == {"D5.Base",target}
        for staged in (True, False):
            label = "report-staged" if staged else "report-published"
            (work/"outputs").write_text("")
            got = shell(label,[*runner,"report",str(staged).lower(),report_version,"targets",target],host,env)
            stats = json.loads(got.splitlines()[-1])
            assert stats["reports_restored"] == stats["reports_requested"] == 1, stats
            assert not staged or (work/"outputs").read_text()=="candidate_sha256="+sha(report_index)+"\n"
            assert sha((host/artifact).read_bytes()) == products[artifact]
            outputs = [host/".lake/build"/file for file in report_files]
            assert {str(file.relative_to(host/".lake/build")):sha(file.read_bytes()) for file in outputs} == report_files
            before = [file.stat().st_mtime_ns for file in outputs]
            sys.path.insert(0,str(payload/"tools/lean-inspector"))
            from independent import produce_modules
            log = out / ("shard-"+label+"-module-work.jsonl")
            log.write_text("")
            with prepared_report_workspace(host,env) as workspace:
                _, _, _, selected = report_prepare(host,target,workspace)
                snapshots = produce_modules(host,selected,[],workspace,work/(label+"-snapshot"),
                    environment=dict(env,STRATALINT_INSPECTOR_MODULE_WORK=str(log)))
            operations = [json.loads(line) for line in log.read_text().splitlines()]
            assert operations == [{"operation":"reuse","module":target,"source":"live"}], operations
            assert len(snapshots)==1 and sha(Path(snapshots[0]).read_bytes())==report_files[str(report_paths(target)[0])]
            assert before == [file.stat().st_mtime_ns for file in outputs]
            assert sha((host/artifact).read_bytes()) == products[artifact]
            report_receipts[label] = dict(stats, selected_modules=1, extracted_modules=0)
            for file in outputs:
                file.unlink()
        shutil.rmtree(host / ".lake/build")
        ordinary = shell("ordinary",[*runner,"","false","","targets",target],host,env)
        ordinary_receipt = json.loads(ordinary.splitlines()[-1])
        assert ordinary_receipt["compiler_restored"]==ordinary_receipt["requested"]==2, ordinary_receipt
        assert ordinary_receipt["reports_restored"]==1 and ordinary_receipt["restored"]==2, ordinary_receipt
        assert sha((host/artifact).read_bytes())==products[artifact]
        shutil.rmtree(host / ".lake/build")
        shell("git-remove-tag",["git","tag","-d",version,version+"-report"],host,env)
        missing = shell("ordinary-miss",[*runner,"","false","","targets",target],host,env)
        assert b"No published module cache yet" in missing
        assert not (host/artifact).exists()
    finally:
        server.shutdown()
        server.server_close()
        thread.join()
    (out/"real-shard.json").write_text(json.dumps({"exact_staged":receipt,"exact_published":published_receipt,"rollback":rollback,
            "ordinary":ordinary_receipt,"reports":report_receipts,"report_files":report[-1],"archive_sha256":sha(shard),
            "candidate_sha256":sha(index),"olean_sha256":products[artifact],"requests":requests},indent=2)+"\n")
