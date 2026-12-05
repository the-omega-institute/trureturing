"""Bounded Release HTTP fixture derived from the verified host replay."""
from contextlib import contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
import shutil
import ssl
import subprocess
import tempfile
import threading
import zipfile

from contract import HELPERS, REPO as repository, read, sha

hit, pending, off_lane = ("D5.Fixture." + label for label in ("Hit", "Pending", "Other"))


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":")).encode()


def put(root, path, data):
    target = root / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data.encode() if isinstance(data, str) else data)
    return target


def run(*args, cwd=None, env=None, **kwargs):
    return subprocess.run(args, cwd=cwd, env=env, check=True, **kwargs)


def git(root, *args):
    return run("git", "-C", root, *args, capture_output=True, text=True).stdout.strip()


def commit(root, message):
    git(root, "add", ".")
    git(root, "-c", "user.name=Final report fixture", "-c", "user.email=fixture@example.invalid",
        "commit", "-m", message)
    return git(root, "rev-parse", "HEAD")


class Release:
    def __init__(self, root):
        self.assets = {}
        self.requests = []
        self.revisions = {}
        self.tip = ""
        self.source = ""
        self.corrupted = None
        cert = root / "loopback.pem"
        key = root / "loopback.key"
        run("openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1",
            "-subj", "/CN=api.github.com", "-addext",
            "subjectAltName=DNS:api.github.com,DNS:github.com,DNS:raw.githubusercontent.com",
            "-keyout", key, "-out", cert, stderr=subprocess.DEVNULL)
        self.cert = cert
        self.tls = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        self.tls.load_cert_chain(cert, key)

    def asset(self, tag, name, data):
        self.assets[tag, name] = data

    def route(self, domain, path, headers):
        self.requests.append((domain, path))
        if domain == "raw.githubusercontent.com":
            prefix = "/" + repository + "/"
            assert path.startswith(prefix), path
            revision, _, name = path[len(prefix):].partition("/")
            return 200, self.revisions[revision][name]
        if domain == "github.com":
            assert headers.get("Authorization") is None
            prefix = f"/{repository}/releases/download/"
            assert path.startswith(prefix), path
            tag, _, name = path[len(prefix):].partition("/")
            data = self.assets[tag, name]
            if (tag, name) == self.corrupted:
                data = data[:-1] + bytes([data[-1] ^ 1])
            return 200, data
        assert domain == "api.github.com", domain
        assert headers.get("Authorization") == "Bearer local-release-fixture"
        prefix = "/repos/" + repository + "/"
        assert path.startswith(prefix), path
        path = path[len(prefix):]
        if path == "branches/dev":
            return 200, encode(dict(name="dev", protected=True, commit=dict(sha=self.tip)))
        if path == f"compare/{self.source}...{self.tip}?per_page=1":
            return 200, encode(dict(ahead_by=1, merge_base_commit=dict(sha=self.source)))
        if path.startswith("git/ref/tags/"):
            tag = path.removeprefix("git/ref/tags/")
            return 200, encode(dict(ref="refs/tags/" + tag, object=dict(type="commit", sha=self.source)))
        if path.startswith("git/matching-refs/tags/") and path.endswith("-part-"):
            tag = path.removeprefix("git/matching-refs/tags/") + "2"
            return 200, encode([dict(ref="refs/tags/" + tag)])
        if path.startswith("releases/tags/"):
            tag = path.removeprefix("releases/tags/")
            assets = [dict(id=n, name=name, state="uploaded", size=len(data), digest="sha256:" + sha(data))
                      for n, ((version, name), data) in enumerate(self.assets.items(), 1) if version == tag]
            if assets:
                return 200, encode(dict(id=123, draft=False, prerelease=False, tag_name=tag, assets=assets))
            return 404, b'{"message":"Not Found"}'
        raise AssertionError(path)

    @contextmanager
    def serve(self):
        release = self

        class Tunnel(BaseHTTPRequestHandler):
            def log_message(self, *_):
                pass

            def do_CONNECT(self):
                domain, _, port = self.path.partition(":")
                assert port == "443"
                self.send_response(200, "Connection established")
                self.end_headers()
                self.wfile.flush()
                self.close_connection = True

                class Request(BaseHTTPRequestHandler):
                    def log_message(self, *_):
                        pass

                    def do_GET(self):
                        status, payload = release.route(domain, self.path, self.headers)
                        self.send_response(status)
                        self.send_header("Content-Length", str(len(payload)))
                        self.end_headers()
                        self.wfile.write(payload)

                    def do_POST(self):
                        release.requests.append(("UNEXPECTED WRITE", self.path))
                        self.send_error(405)

                with release.tls.wrap_socket(self.connection, server_side=True) as connection:
                    Request(connection, self.client_address, self.server)

        with ThreadingHTTPServer(("127.0.0.1", 0), Tunnel) as proxy:
            worker = threading.Thread(target=proxy.serve_forever, daemon=True)
            worker.start()
            try:
                yield f"http://127.0.0.1:{proxy.server_port}"
            finally:
                proxy.shutdown()
                worker.join()


def prepare_source(root, show, support):
    root.mkdir()
    git(root, "init", "--quiet")
    put(root, ".gitignore", "/.lake/\n/report-workflow/\n/tools/.release-sha256\n/tools/scripts/worktree/\n/tools/lean-inspector/\n/tools/StrataLint.Lean/bin/\n")
    for file in HELPERS:
        put(root, file, show(file))
    put(root, "lean-toolchain", show("lean-toolchain"))
    put(root, "lakefile.toml", 'name = "trureturing"\n')
    put(root, "lake-manifest.json", show("lake-manifest.json"))
    for path, name, build in (("Reg", "reg", "../.lake/build/reg"),
                              ("tools/lean-inspector-reg", "regInspector", "../../.lake/build/reg-inspector"),
                              ("tools/lean-inspector-interface", "leanInspectorInterface", "../../.lake/build/interface")):
        put(root, path + "/lakefile.toml", f'name = "{name}"\nbuildDir = "{build}"\n')
    for n, name in enumerate((hit, pending, off_lane)):
        put(root, name.replace(".", "/") + ".lean", f"def reportFixture{n} : Nat := {n}\n")
    selection = lambda *values: {"include": [{"pattern": pattern, "optional": False} for pattern in values],
                                 "exclude": []}
    put(root, "lean-report-inputs.json", encode(dict(schema_version=1,
        report_modules=selection("D5/Fixture/*.lean"), inspector_sources=selection(), config_inputs=selection(),
        producer_scopes={"lean-report": selection("lean-report-inputs.json", "tools/scripts/report/lean-report-selection.py"),
                         "scribe-content": selection()})))
    loader = "tools/scripts/report/lean-report-selection.py"
    put(root, loader, (support / loader).read_bytes())
    # Run the real managed CLI using the already built and released DLL.
    # This MSBuild fixture supplies the published files at the ordinary source-build destination.
    project = f'''<Project DefaultTargets="Build">
      <ItemGroup><Producer Include="{support / "managed"}/*" /></ItemGroup>
      <Target Name="Restore" />
      <Target Name="Build"><Copy SourceFiles="@(Producer)" DestinationFolder="bin/Release/net10.0" /></Target>
    </Project>'''
    put(root, "tools/StrataLint.Lean/StrataLint.Lean.csproj", project)
    return commit(root, "Pinned compiler report-lane fixture")


def fixture_archive(root, release, source):
    from lean_module_cache import checkout_targets, shard_fingerprint
    from lean_module_shards import (
        PROJECT_BUILD, inspector_publication, pack_shard, read_artifact_hashes, report_paths,
    )
    public = inspector_publication()
    modules, targets = checkout_targets(root, kind="report", requested=[hit, pending, off_lane])
    assert all(targets[name]["report_inputs"] for name in (hit, pending, off_lane))
    for name in (hit, off_lane):
        path = modules[name].source
        paths = [root / PROJECT_BUILD / p for p in report_paths(name)]
        archive, sidecar, trace = paths
        archive.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=root) as scratch:
            report = Path(scratch) / public.RAW
            row = dict(module=name, source_path=path.as_posix(), source_sha256="sha256:" + sha((root / path).read_bytes()),
                       imports=[], declarations=[])
            report.write_bytes(public.materials.canonical_json(dict(modules=[row], schema=public.materials.REPORT_SCHEMA)))
            with zipfile.ZipFile(public.member(report, ".materials.zip"), "w"):
                pass
            public.write_origin(report, name, dict(inspector_executable_sha256="a" * 64, producer_sources_sha256="b" * 64),
                                dict(schema="stratalint-judge-input-projection-v1", module=name, inputs=[]))
            public.zip_files(archive, [(public.RAW + suffix, public.member(report, suffix))
                                       for suffix in ("", ".materials.zip", ".provenance.json")])
        hash_value, = read_artifact_hashes(root, dict(files=[str(archive)], traces=[], localTraces=[]))
        sidecar.write_text(hash_value)
        trace.write_bytes(encode(dict(outputs=hash_value + ".zip", depHash="0" * 16,
                                      schemaVersion="2025-09-10", inputs=[], synthetic=True, log=[])))
    mathlib_pin, = [row for row in read(root / "lake-manifest.json")["packages"] if row["name"] == "mathlib"]
    mathlib, version_pin = mathlib_pin["rev"], mathlib_pin["inputRev"]
    group = [hit, off_lane]
    fingerprint = shard_fingerprint(mathlib, targets, group, kind="report")
    version = f"lean-modules-{source}-report"
    name = f"early-report-{fingerprint}.tar.gz"
    path = root / name
    pack_shard(root, modules, group, path, fingerprint, kind="report")
    archive = path.read_bytes()
    path.unlink()
    layout = dict(schema="report-progress-v1", source=source, mathlib=mathlib,
                  groups={"verified": dict(members={n: targets[n]["key"] for n in group}, fingerprint=fingerprint, asset=name)})
    release.asset(version, "report-progress-v1.json", encode(layout))
    release.asset(version + "-part-2", name, archive)
    expected = {str(p): sha((root / PROJECT_BUILD / p).read_bytes()) for p in report_paths(hit)}
    shutil.rmtree(root / PROJECT_BUILD)
    plan = dict(schema="lean-module-shards-v1", kind="report", source=source, version=version,
                compiler_version=version.removesuffix("-report"), mathlib=mathlib, mathlib_version=version_pin,
                targets=targets, lanes=[["first", "second"], [], ["other"]],
                shards=dict(first={"members": [hit, pending]}, second={"members": [hit]}, other={"members": [off_lane]}))
    return plan, expected, (version + "-part-2", name), sha(archive)


def manifest(root):
    build = root / ".lake/build"
    return {p.relative_to(build).as_posix(): sha(p.read_bytes()) for p in sorted(build.rglob("*")) if p.is_file()}


