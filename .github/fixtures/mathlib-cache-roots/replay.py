"""Run the literal host shells with a bounded real Cache CLI and native lock probes."""
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
import fcntl
import hashlib
import http.server
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time

SKILL = "skills/lean-optimize/references/trureturing.md"
PIN = "Meta/lean-cache-ensure/mise.toml"
ISSUER = "Meta/tools-release.json"
TOOL = "http:trureturing-compiled-judge-runtime"
RUNTIME = TOOL.removeprefix("http:")
ROOTS = [["Mathlib"], ["Mathlib.Tactic", "Mathlib.Analysis.Fourier.Inversion"]]
PROBE = "CONTROLLED_LAKE "
HOSTED_RUNNERS = {"ubuntu-24.04-arm": ("Linux", "aarch64"), "macos-26": ("Darwin", "arm64")}


def blocks(data):
    return [block for block in re.findall(r"```sh\n(.*?)```", data.decode(), re.S)
            if "lake exe cache get" in block or " fetch-mathlib-roots" in block]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def receipt(path):
    return {"bytes": path.stat().st_size, "sha256": digest(path)}


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def log_run(argv, cwd, env, path, expected=0, *, deadline=360):
    with path.open("wb") as out:
        done = subprocess.run(argv, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT, timeout=deadline)
    message = path.read_text(errors="replace")
    print(path.stem, done.returncode, flush=True)
    assert done.returncode == expected, (argv, done.returncode, message[-3000:])
    return message


def git(repository, *args):
    return subprocess.check_output(["git", "-C", repository, *args])


def advance(cwd, phase, expected):
    assert git(cwd, "rev-parse", "HEAD").decode().strip() == expected, phase


@contextmanager
def mirror(stock):
    traffic = []

    class Storage(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            route = re.fullmatch(r"/(real|synthetic)/f/([0-9a-f]{16}\.ltar)", self.path)
            name = route[2] if route else self.path
            data = None
            if route and route[1] == "real" and name in stock:
                data = stock[name].read_bytes()
            status = 200 if data is not None else 404
            traffic.append(dict(scope=route[1] if route else "unexpected", name=name, status=status))
            self.send_response(status)
            self.send_header("Content-Length", str(len(data) if data is not None else 0))
            self.end_headers()
            if data is not None:
                self.wfile.write(data)

        def log_message(self, *_):
            pass

    class Server(http.server.ThreadingHTTPServer):
        request_queue_size = 256

    with Server(("127.0.0.1", 0), Storage) as server:
        thread = threading.Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            yield f"http://127.0.0.1:{server.server_port}", traffic
        finally:
            server.shutdown()
            thread.join()


def stage_assets(spec, folder, local=None):
    assert len(spec) == 90
    if local is None:
        folder.mkdir()

    def fetch(item):
        name, expected = item
        assert re.fullmatch(r"[0-9a-f]{16}\.ltar", name) and 0 < expected["bytes"] < 5_000_000
        if local:
            path = local / name
        else:
            path = folder / name
            url = f"https://cache.mathlib.org/mathlib4-master/f/{name}"
            subprocess.run(["curl", "--disable", "--fail", "--silent", "--show-error", "--location",
                            "--proto", "=https", "--max-time", "40", "--max-filesize", str(expected["bytes"]),
                            "--output", path, url], check=True, timeout=45)
        assert receipt(path) == expected, name
        return name, path

    with ThreadPoolExecutor(max_workers=8) as pool:
        return dict(pool.map(fetch, sorted(spec.items())))


def init_cache_source(destination, source, *, synthetic):
    destination.mkdir()
    for name in ("lakefile.lean", "lake-manifest.json", "lean-toolchain"):
        (destination / name).symlink_to(source / name)
    if synthetic:
        modules = {"Mathlib": "import Mathlib.Tactic\nimport Mathlib.Analysis.Fourier.Inversion\nimport Mathlib.OnlyFull\n",
                   "Mathlib.Tactic": "def tacticFixture := 1\n",
                   "Mathlib.Analysis.Fourier.Inversion": "def inversionFixture := 2\n",
                   "Mathlib.OnlyFull": "def fullFixture := 3\n"}
        for module, code in modules.items():
            path = destination.joinpath(*module.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(code)
    else:
        (destination / "Mathlib").symlink_to(source / "Mathlib")
        (destination / "Mathlib.lean").write_text("import Mathlib.Init\n")
    git(destination, "init", "-q")
    git(destination, "remote", "add", "origin", "https://github.com/leanprover-community/mathlib4.git")


def lake_probe():
    """Invoked as the real wrapper's Lake child by the explicitly scoped fixture."""
    argv = sys.argv[2:]
    root = Path.cwd()
    if argv[:3] == ["script", "run", "leanInspectorInterface/interfacePaths"]:
        host = root.parent
        rows = []
        for module in argv[3:]:
            rel = Path(*module.split("."))
            rows.append([str(host / ".lake/packages/leanInspectorInterface/tools/lean-inspector-interface" /
                             rel.with_suffix(".lean")),
                         str(host / ".lake/build/lean-inspector/reg-interface/lib/lean" / rel.with_suffix(".olean"))])
        print(json.dumps(rows))
        return
    assert argv[:3] == ["exe", "cache", "get"], argv
    assert argv[3:] in [[], *ROOTS, ["Mathlib.NoSuchModule"], ["Mathlib.Init"]], argv
    guards = {}
    lock_id = sha(str(root / ".lake").encode())
    for name, path in {
        "managed": Path.home() / ".cache/stratalint-lean-cache-guards" / (lock_id + ".lock"),
        "tools": root / "build/tools-releases/install.lock",
    }.items():
        with path.open("rb") as stream:
            try:
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                guards[name] = True
            else:
                raise RuntimeError(f"Parent did not hold {name} lock at {path}")
    reader = Path(os.environ["STRATALINT_LEAN_PRODUCER_DLL"])
    adapter = Path(os.environ["STRATALINT_LEAN_READER_GIT"])
    assert reader.is_file() and adapter.is_file()
    print(PROBE + json.dumps(dict(argv=argv, cwd=str(root), guards=guards, reader_sha256=digest(reader),
                                  adapter=str(adapter))), file=sys.stderr, flush=True)
    if os.environ.get("MATHLIB_CACHE_TEST_HANG") == "1":
        signal.pause()
        raise RuntimeError("The bounded cache runner did not terminate the child")
    cache = os.environ["REAL_CACHE"]
    if argv[3:] == ["Mathlib.Init"]:
        os.chdir(os.environ["REAL_MATHLIB_SOURCE"])
    else:
        os.chdir(os.environ["SYNTHETIC_MATHLIB_SOURCE"])
    os.execv(cache, [cache, *argv[2:]])


def assert_row(row, name, status, args=None, *, scope="synthetic", count=0, issuer=False):
    assert row["case"] == name and row["exit"] == status and row["issuer"] == issuer, row
    requests = row["requests"]
    assert len(requests) == count and len({query["name"] for query in requests}) == count, row
    assert all(query["scope"] == scope and query["status"] == (200 if scope == "real" else 404)
               for query in requests), row
    if args is None:
        assert row["child"] is None, row
    else:
        child = row["child"]
        assert child["argv"] == ["exe", "cache", "get", *args] and child["cwd"] == row["worktree"], row
        assert child["guards"] == {"managed": True, "tools": True} and child["adapter"].startswith("/"), row
        assert re.fullmatch(r"[0-9a-f]{64}", child["reader_sha256"]), row


def verify(config, record, spec, out, runner=None, run=None):
    if runner:
        assert (record["system"], record["machine"]) == HOSTED_RUNNERS[runner]
        assert record["run"] == run
    assert record["config_sha256"] == receipt(out / "config.json")["sha256"]
    assert json.loads((out / "config.json").read_bytes()) == config
    assert all(record[k] == config[k] for k in ("head", "base", "pin_rollback", "mathlib", "profile_sha256", "issuer_sha256"))
    rows = record["rows"]
    expected = {}
    for i, args in enumerate(ROOTS):
        count = (4, 2)[i]
        expected[f"missing-issuer-original-{i}"] = (127, None, 0, False)
        expected[f"retired-{i}"] = (0, args, count, False)
        expected[f"historical-{i}"] = (0, args, count, True)
        expected[f"issuer-present-{i}"] = (0, args, count, True)
        expected[f"issuer-clean-{i}"] = (0, args, count, True)
        retired = {x["name"] for x in rows[f"retired-{i}"]["requests"]}
        for label in ("historical", "issuer-present", "issuer-clean"):
            assert {x["name"] for x in rows[f"{label}-{i}"]["requests"]} == retired
        old_path = out / f"historical-{i}.sh"
        new_path = out / f"retired-{i}.sh"
        assert old_path.read_text() == config["old_blocks"][i]
        assert new_path.read_text() == config["candidate_blocks"][i]
        assert (out / f"issuer-present-{i}.sh").read_bytes() == new_path.read_bytes()
        assert (out / f"issuer-clean-{i}.sh").read_bytes() == new_path.read_bytes()
    assert {x["name"] for x in rows["retired-1"]["requests"]} < {x["name"] for x in rows["retired-0"]["requests"]}
    expected.update({name: (2, None, 0, False) for name in
                     ("no-root", "empty-root", "option-root", "file-root", "glob-root", "trailing-option", "malformed-root", "pin-rollback",
                      "ensure-unconfirmed", "ensure-invalid-restore", "bare-fetch-rejects-suffix")})
    expected["unknown-root"] = (0, ["Mathlib.NoSuchModule"], 0, False)
    expected["bare-fetch"] = (0, [], 4, False)
    expected["rollback-bare-fetch"] = (0, [], 4, False)
    expected["reader-imports"] = (0, None, 0, False)
    expected["blocked-install-guard"] = (1, None, 0, True)
    expected["wrong-issuer-stamp"] = (1, None, 0, True)
    expected["issuer-legacy-exclusion"] = (1, None, 0, True)
    expected["issuer-managed-timeout"] = (2, ROOTS[0], 0, True)
    assert all(row["revision"] == config["base" if label.startswith("historical-") else
                                         "pin_rollback" if label.startswith(("pin-rollback", "rollback-")) else "head"]
               for label, row in rows.items())
    assert set(rows) == {*expected, "restored-init"}
    for name, (status, args, count, issuer) in expected.items():
        assert_row(rows[name], name, status, args, count=count, issuer=issuer)
    for name, needle in {
        "unknown-root": "is not covered by the olean cache",
        "pin-rollback": "Usage:",
        "ensure-unconfirmed": "full build requires explicit FULL_BUILD=1",
        "ensure-invalid-restore": "RESTORE_DEPENDENCIES must be 0 or 1",
        "reader-imports": "PACKAGED_READERS_OK",
        "blocked-install-guard": "tools installation guard is busy or unavailable",
        "wrong-issuer-stamp": "does not match Meta/tools-release.json",
        "issuer-legacy-exclusion": "Meta/tools-release.json is present",
        "restored-init": "Decompressed 90 file(s)",
    }.items():
        assert needle in (out / f"{name}.log").read_text(errors="replace"), name
    assert (out / "pin-rollback.sh").read_text() == config["candidate_blocks"][0]
    assert_row(rows["restored-init"], "restored-init", 0, ["Mathlib.Init"], scope="real", count=90)
    assert {x["name"] for x in rows["restored-init"]["requests"]} == set(spec) == set(record["downloaded"])
    assert record["downloaded"] == spec
    assert receipt(out / "Mathlib/Init.olean") == {
        key: config["artifact"][key] for key in ("bytes", "sha256")
    } == record["artifact"]
    assert record["installed_tools_preserved"] and record["clean_host_files_preserved"]
    assert 299 <= record["timeout_seconds"] < 480
    assert "lake timed out after 300 seconds" in (out / "issuer-managed-timeout.log").read_text()
    assert {rows[f"{label}-{i}"]["child"]["reader_sha256"]
            for i in range(2) for label in ("retired", "issuer-clean", "issuer-present", "historical")} == {
                rows["rollback-bare-fetch"]["child"]["reader_sha256"]
            }


def prepare_host(repository, scratch, config, env, out, local_packages=None):
    host = scratch / "host"
    git(repository, "worktree", "add", "--detach", "--no-checkout", host, config["head"])
    paths = ("/.gitignore\n/.gitattributes\n/Makefile\n/lean-toolchain\n/lakefile.toml\n/lake-manifest.json\n/global.json\n/Reg/\n"
             "/Meta/\n/.config/\n/.github/\n/skills/lean-optimize/\n/src/README.md\n/tools/user-fixture/\n")
    subprocess.run(["git", "-C", host, "sparse-checkout", "set", "--no-cone", "--stdin"],
                   input=paths.encode(), check=True)
    git(host, "reset", "--hard", config["head"])
    assert not os.path.samefile(git(host, "rev-parse", "--absolute-git-dir").decode().strip(),
                                git(host, "rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip())
    real_lake = shutil.which("lake", path=env["PATH"])
    assert real_lake
    log_run([real_lake, "--version"], host, env, out / "lake-version.log")
    if local_packages:
        packages = host / ".lake/packages"
        packages.mkdir(parents=True)
        for package in json.loads((host / "Reg/lake-manifest.json").read_bytes())["packages"]:
            if package["type"] != "git":
                continue
            donor = local_packages / package["name"]
            target = packages / package["name"]
            git(host, "clone", "--quiet", "--shared", "--no-checkout", donor, target)
            git(target, "remote", "set-url", "origin", package["url"])
            if package["name"] == "mathlib":
                # The local Cache binary consumes the same pinned sources by reference.
                git(target, "update-ref", "HEAD", package["rev"])
                for name in ("lakefile.lean", "lake-manifest.json", "lean-toolchain", "Mathlib"):
                    (target / name).symlink_to(donor / name)
            else:
                git(target, "checkout", "--quiet", "--detach", package["rev"])
    else:
        log_run([real_lake, "-d", "Reg", "env", "true"], host, env, out / "resolve-reg.log")
        log_run([real_lake, "build", "@mathlib/cache"], host, env, out / "build-cache.log")
    return host


def main(config_path, out, repository, local_packages=None, local_assets=None, local_mirror=None):
    config = json.loads(config_path.read_bytes())
    spec = json.loads(Path(__file__).with_name("init-assets.json").read_bytes())
    out.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(config_path, out / "config.json")
    with tempfile.TemporaryDirectory(prefix="mathlib-roots-", dir=out.parent) as tmp:
        scratch = Path(tmp).resolve()
        env = {k: v for k, v in os.environ.items() if not k.startswith(("GIT_", "GH_", "GITHUB_TOKEN", "ACTIONS_", "SSH_AUTH_SOCK",
                 "MATHLIB_CACHE_", "STRATALINT_", "TRURETURING_", "LAKE_", "MISE_"))}
        env.update(MISE_CEILING_PATHS=str(scratch), STRATALINT_CACHE_WRITES="false", STRATALINT_ACCEPT_COLD_BUILD="1",
                   MATHLIB_NO_CACHE_ON_UPDATE="1",
                   FULL_BUILD="0", MISE_ACTIVATE_AGGRESSIVE="1", MISE_TRUSTED_CONFIG_PATHS=str(scratch),
                   LEAN_NUM_THREADS="2", MSBUILDDISABLENODEREUSE="1", UseSharedCompilation="false",
                   DOTNET_CLI_USE_MSBUILD_SERVER="0", PYTHONDONTWRITEBYTECODE="1", RUNNER_TEMP=str(scratch))
        host = scratch / "host"
        try:
            prepare_host(repository, scratch, config, env, out, local_packages)
            run_replay(config, spec, out, scratch, host, env, local_assets, local_packages, local_mirror)
        finally:
            if host.exists():
                git(repository, "worktree", "remove", "--force", host)


def run_replay(config, spec, out, scratch, host, env, local_assets=None, local_packages=None, local_mirror=None):
    source = host / ".lake/packages/mathlib"
    assert git(source, "rev-parse", "HEAD").decode().strip() == config["mathlib"]
    cache = (local_packages / "mathlib" if local_packages else source) / ".lake/build/bin/cache"
    assert cache.is_file()
    command = [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--lake-probe"]
    shim = scratch / "bin/lake"
    shim.parent.mkdir()
    shim.write_text("#!/bin/sh\nexec " + shlex.join(command) + ' "$@"\n')
    shim.chmod(0o755)
    env.update(PATH=str(shim.parent) + os.pathsep + env["PATH"], LAKE_BIN=str(shim), REAL_CACHE=str(cache),
               REAL_MATHLIB_SOURCE=str(scratch / "positive"), SYNTHETIC_MATHLIB_SOURCE=str(scratch / "small"))
    positive, synthetic = (Path(env[k]) for k in ("REAL_MATHLIB_SOURCE", "SYNTHETIC_MATHLIB_SOURCE"))
    init_cache_source(positive, source, synthetic=False)
    init_cache_source(synthetic, source, synthetic=True)
    dependencies = [source.parent / item["name"] for item in json.loads((source / "lake-manifest.json").read_bytes())["packages"]]
    assert all(path.is_dir() for path in dependencies)
    stock = stage_assets(spec, scratch / "assets", local_assets)
    issuer = host / ISSUER
    pin = host / PIN
    tools = host / "tools"
    old_issuer = git(host, "show", f"{config['issuer_base']}:{ISSUER}")
    assert sha(old_issuer) == config["issuer_sha256"]
    assert blocks((host / SKILL).read_bytes()) == config["candidate_blocks"]
    assert blocks(git(host, "show", f"{config['base']}:{SKILL}")) == config["old_blocks"]
    assert digest(pin) == config["profile_sha256"]
    assert not tools.exists()
    if issuer.exists():
        assert issuer.read_bytes() == old_issuer
        issuer.unlink()
    if local_mirror:
        saved = pin.read_text()
        local_asset, = re.findall(re.escape(local_mirror) + r"/([^\s\"]+)", saved)
        for case in ("missing", "wrong"):
            broken = saved.replace(f"{local_mirror}/{local_asset}", f"{local_mirror}/{case}/{local_asset}")
            broken = re.sub(r'(?m)^(version = ")([^"]+)"$', r'\g<1>\g<2>.' + case + '"', broken, count=1)
            pin.write_text(broken)
            message = log_run(["/bin/bash", "-c", config["candidate_blocks"][0]], host, env,
                              out / f"runtime-asset-{case}.log", 1)
            assert (("404" if case == "missing" else "checksum") in message.lower()
                    and not tools.exists()), message[-1400:]
        pin.write_text(saved)
    rows = {}
    with mirror(stock) as (url, traffic):
        def run(case, shell, exit=0, *, actual=False, overrides=None, deadline=360):
            script = out / f"{case}.sh"
            script.write_text(shell)
            cache_dir = scratch / f"received-{case}"
            scope = "real" if actual else "synthetic"
            paths = [positive, *dependencies] if actual else [synthetic]
            first = len(traffic)
            report = log_run(["/bin/bash", script], host, env | {
                "MATHLIB_CACHE_GET_URL": f"{url}/{scope}", "MATHLIB_CACHE_DIR": str(cache_dir),
                "LEAN_SRC_PATH": os.pathsep.join(map(str, paths)),
            } | (overrides or {}), out / f"{case}.log", exit, deadline=deadline)
            child = [json.loads(line[len(PROBE):]) for line in report.splitlines() if line.startswith(PROBE)]
            assert len(child) <= 1, child
            row = dict(case=case, exit=exit, requests=sorted(traffic[first:], key=lambda x: x["name"]),
                       child=child[0] if child else None, issuer=issuer.is_file(), worktree=str(host),
                       revision=git(host, "rev-parse", "HEAD").decode().strip())
            rows[case] = row
            save(out / "partial.json", rows)
            return cache_dir

        old, new = config["old_blocks"], config["candidate_blocks"]
        for i, shell in enumerate(old):
            run(f"missing-issuer-original-{i}", shell, 127)
        for i, shell in enumerate(new):
            run(f"retired-{i}", shell)
        prefix = new[0].strip().removesuffix(" Mathlib")
        assert prefix.endswith(" fetch-mathlib-roots")
        # Start from the same clean state with the live issuer and no archive.
        tools.rename(scratch / "retired-tools")
        issuer.write_bytes(old_issuer)
        assert not (host / "tools").exists()
        run("issuer-clean-0", new[0])
        unrelated = tools / "user-fixture/untracked"
        unrelated.parent.mkdir(parents=True)
        unrelated.write_bytes(b"untracked host tools input")
        tracked = tools / "user-fixture/tracked"
        tracked.write_bytes(b"tracked host tools input")
        git(host, "add", "-f", "--", str(tracked))
        run("issuer-clean-1", new[1])
        clean_preserved = (unrelated.read_bytes() == b"untracked host tools input" and
                           tracked.read_bytes() == b"tracked host tools input" and
                           bool(git(host, "ls-files", "--", str(tracked))) and
                           not (tools / ".release-sha256").exists())
        assert clean_preserved
        git(host, "reset", "--quiet", "HEAD", "--", str(tracked))
        tools.rename(scratch / "issuer-clean-tools")
        (scratch / "retired-tools").rename(tools)
        issuer.unlink()
        for name, suffix in {"no-root": "", "empty-root": ' ""', "option-root": " --repo=example/example",
                             "file-root": " Mathlib/Init.lean", "glob-root": " 'Mathlib.*'",
                             "trailing-option": " Mathlib --help", "malformed-root": " Mathlib..Init"}.items():
            run(name, prefix + suffix, 2)
        run("unknown-root", prefix + " Mathlib.NoSuchModule")
        bare = prefix.removesuffix("fetch-mathlib-roots") + "fetch-mathlib"
        run("bare-fetch", bare)
        run("bare-fetch-rejects-suffix", bare + " Mathlib", 2)
        run("ensure-unconfirmed", "make lean-cache-ensure", 2)
        run("ensure-invalid-restore", "make lean-cache-ensure FULL_BUILD=1 RESTORE_DEPENDENCIES=x", 2)
        run("reader-imports", prefix.removesuffix(f'{RUNTIME} --host-root "$PWD" fetch-mathlib-roots') +
            f"""python3 -I -B -c 'import importlib, pathlib, shutil, sys
root = pathlib.Path(shutil.which("{RUNTIME}")).resolve().parent / "tools/scripts/worktree"
sys.path.insert(0, str(root))
for name in ("lean_artifact_inventory", "lean_module_cache", "lean_module_shards"):
    module = importlib.import_module(name)
    assert pathlib.Path(module.__file__).resolve().parent == root
print("PACKAGED_READERS_OK")'""")

        git(host, "switch", "--detach", config["pin_rollback"])
        issuer.unlink(missing_ok=True)
        assert digest(pin) == config["old_pin_sha256"]
        run("pin-rollback", new[0], 2)
        run("rollback-bare-fetch", bare)
        runtime = subprocess.check_output(
            ["mise", "-C", str(pin.parent), "exec", TOOL, "--", "/usr/bin/which", RUNTIME],
            cwd=host, env=env, text=True).strip()
        history_env = {"STRATALINT_LEAN_PRODUCER_DLL": str(Path(runtime).resolve().parent / "managed/StrataLint.Lean.dll")}
        reg_dir = host / ".config/mise/conf.d"
        for key, binary in (("TRURETURING_INTERFACE_INVENTORY", "trureturing-interface-inventory"),
                            ("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest")):
            history_env[key] = subprocess.check_output(["mise", "-C", str(reg_dir), "exec",
                "http:trureturing-interface-inventory", "--", "/usr/bin/which", binary], cwd=host, text=True,
                env=env | {"MISE_OVERRIDE_CONFIG_FILENAMES": "reg-interface.toml",
                           "MISE_CEILING_PATHS": str(reg_dir.parent)}).strip()
            assert Path(history_env[key]).is_file()
        # Use the original installed archive in the original linked checkout.
        git(host, "switch", "--detach", config["base"])
        advance(host, "historical", config["base"])
        issuer.write_bytes(old_issuer)
        tools.rename(scratch / "candidate-tools")
        releases = host / "build/tools-releases"
        releases.rename(scratch / "candidate-install-lock")
        log_run([sys.executable, "-I", "-B", ".github/scripts/install-tools.py"],
                host, env, out / "install-historical-tools.log")
        for i, shell in enumerate(old):
            run(f"historical-{i}", shell, overrides=history_env)
        git(host, "switch", "--detach", config["head"])
        advance(host, "restored", config["head"])
        assert issuer.read_bytes() == old_issuer
        assert digest(pin) == config["profile_sha256"]
        stamp = tools / ".release-sha256"
        stamp_contents = stamp.read_bytes()
        stamp.write_bytes(b"wrong archive\n")
        run("wrong-issuer-stamp", new[0], 1)
        stamp.write_bytes(stamp_contents)
        with (releases / "install.lock").open("ab") as install_lock:
            fcntl.flock(install_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            run("blocked-install-guard", new[0], 1)
        run("issuer-legacy-exclusion", bare, 1)
        launcher = tools / "scripts/worktree/lean-cache-run.sh"
        original = launcher.read_bytes()
        launcher.write_bytes(b"exit 97\n")
        for i, shell in enumerate(new):
            run(f"issuer-present-{i}", shell)
        installed_preserved = (launcher.read_bytes() == b"exit 97\n" and stamp.read_bytes() == stamp_contents)
        assert installed_preserved
        launcher.write_bytes(original)
        started = time.monotonic()
        run("issuer-managed-timeout", new[0], 2, overrides={
            "MATHLIB_CACHE_TEST_HANG": "1",
            "STRATALINT_LEAN_CACHE_TIMEOUT_SECONDS": "1",
        }, deadline=480)
        elapsed = time.monotonic() - started
        for path in ((releases / "install.lock"),
                     (Path.home() / ".cache/stratalint-lean-cache-guards" / (sha(str(host / ".lake").encode()) + ".lock"))):
            with path.open("ab") as guard:
                fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
        tools.rename(scratch / "historical-tools")
        releases.rename(scratch / "historical-archive")
        issuer.unlink()
        downloads = run("restored-init", prefix + " Mathlib.Init", actual=True)
        olean = positive / ".lake/build/lib/lean/Mathlib/Init.olean"
        (out / "Mathlib").mkdir()
        shutil.copyfile(olean, out / "Mathlib/Init.olean")
        record = {key: config[key] for key in ("head", "base", "pin_rollback", "mathlib", "profile_sha256", "issuer_sha256")}
        record.update(system=platform.system(), machine=platform.machine(), config_sha256=digest(out / "config.json"),
                      rows=rows, artifact=receipt(olean),
                      installed_tools_preserved=installed_preserved, clean_host_files_preserved=clean_preserved,
                      timeout_seconds=elapsed,
                      downloaded={file.name: receipt(file) for file in downloads.glob("*.ltar")},
                      run={key: os.environ.get("GITHUB_" + key.upper()) for key in ("run_id", "run_attempt", "sha")})
        save(out / "http.json", traffic)
        verify(config, record, spec, out)
        save(out / "results.json", record)


if __name__ == "__main__":
    if sys.argv[1] == "--lake-probe":
        lake_probe()
    else:
        main(*(Path(arg).resolve() for arg in sys.argv[1:]))
