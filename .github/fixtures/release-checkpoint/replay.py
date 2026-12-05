"""Compare exact action shell bodies through historical and independent installs."""
from pathlib import Path
from tempfile import TemporaryDirectory
import fcntl
import hashlib
import json
import os
import shutil
import signal
import socket
import subprocess

import argparse
import platform
import sys
import tarfile
import tomllib

here = Path(__file__).resolve().parent
action = ".github/actions/lean-cache-release-seed/action.yml"
profile = "Meta/release-checkpoint/mise.toml"
HISTORICAL = "9421942dbd5dc6c552c260985ac3447ff267ed5b"
TOOL = "http:trureturing-compiler-cache"
RUNTIME = "http:trureturing-compiled-judge-runtime"
REG_CONFIG = ".config/mise/conf.d"
CONFIG = {}
REPO = None
LOCAL = None
COMMANDS = {}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def host(path, revision=None):
    return subprocess.check_output(["git", "-C", REPO, "show", (revision or CONFIG["base"]) + ":" + path])

def bodies(data):
    import re
    result = {}
    for key in ("resumed", "checkpoint"):
        body = re.search(rb"(?ms)^    - id: " + key.encode() + rb"\n(.*?)(?=^    - |\Z)", data)
        found = re.search(rb"(?ms)^      run: \|\n((?:^        [^\n]*\n)+)", body[1])
        result[key] = "".join(row[8:] + "\n" for row in found[1].decode().splitlines())
    return result

def download(url, destination, digest):
    if not destination.exists():
        subprocess.run(["curl", "--fail", "--silent", "--show-error", "--location", "--max-time", "180",
                        "--output", destination, url], check=True)
    assert sha(destination) == digest, destination

def install_asset(app, env, directory, tool, executable, filename="mise.toml"):
    folder = app / directory
    scoped = env | {"MISE_OVERRIDE_CONFIG_FILENAMES": filename,
                    "MISE_CEILING_PATHS": str(folder.parent),
                    "MISE_TRUSTED_CONFIG_PATHS": os.pathsep.join((str(app), str(folder)))}
    command = ["mise", "-C", folder]
    subprocess.run(command + ["install", tool], cwd=app, env=scoped, check=True)
    binary = Path(subprocess.check_output(command + ["which", executable, "--tool", tool],
                                        cwd=app, env=scoped, text=True).strip()).resolve()
    assert binary.is_file()
    return binary

def isolated_env(app, work):
    empty = work / "empty.toml"
    empty.write_text("")
    state = work / "mise"
    return {k:v for k,v in os.environ.items() if not k.startswith(("MISE_", "STRATALINT_", "GIT_"))} | {
        "PATH": str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"],
        "MISE_GLOBAL_CONFIG_FILE": str(empty), "MISE_SYSTEM_CONFIG_FILE": str(empty),
        "MISE_DATA_DIR": str(state / "data"), "MISE_CACHE_DIR": str(state / "cache"),
        "MISE_STATE_DIR": str(state / "state"), "MISE_CONFIG_DIR": str(state / "config"),
        "MISE_TRUSTED_CONFIG_PATHS": str(app), "MISE_NO_HOOKS": "1", "MISE_QUIET": "1", "MISE_YES": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    }

def package_checkout(app, package):
    name, revision, url = package["name"], package["rev"], package["url"]
    target = app / ".lake/packages" / name
    target.mkdir(parents=True)
    git(target, "init", "-q")
    git(target, "remote", "add", "origin", url)
    if LOCAL:
        donor = LOCAL.parent / "cache-prepare-workspace/mac-host/.lake/packages" / name
        assert git(donor, "rev-parse", "HEAD") == revision, (name, revision)
        objects = git(donor, "rev-parse", "--path-format=absolute", "--git-path", "objects")
        (target / ".git/objects/info/alternates").write_text(objects+"\n")
    else:
        git(target, "config", "remote.origin.promisor", "true")
        git(target, "config", "remote.origin.partialclonefilter", "blob:none")
        git(target, "fetch", "--depth=1", "--filter=blob:none", "--no-tags", "origin", revision)
    git(target, "config", "core.sparseCheckout", "true")
    sparse = ["/lakefile.lean", "/lakefile.toml", "/lean-toolchain", "/lake-manifest.json"]
    if name == "leanInspectorInterface":
        sparse += ["/reg-interface/", "/tools/lean-inspector-interface/"]
    (target / ".git/info/sparse-checkout").write_text("\n".join(sparse) + "\n")
    git(target, "checkout", "--quiet", "--detach", revision)

def prepare_reg(app, work, env):
    interface = install_asset(app, env, REG_CONFIG, "http:trureturing-interface-inventory",
                              "trureturing-interface-inventory", "reg-interface.toml")
    owner = install_asset(app, env, REG_CONFIG, "http:trureturing-reg-workspace",
                          "trureturing-reg-workspace", "reg-workspace.toml")
    subprocess.run(["lake", "-d", "Reg", "env", "true"], cwd=app, env=env, check=True)
    binding = json.loads(subprocess.check_output([interface, app], cwd=app, env=env))
    assert binding["sources"] and binding["source_dir"].startswith(".lake/packages/leanInspectorInterface/")
    return {"interface_binary": sha(interface), "workspace_binary": sha(owner), "binding": binding}

def tree(path):
    return {p.relative_to(path).as_posix(): sha(p) for p in sorted(path.rglob("*")) if p.is_file()}


def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args], text=True).strip()


def fixture(work, *, registered=False, aggregate=False, minimal=False):
    app = work / "app"
    app.mkdir()

    def write(path, data):
        target = app / path
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(data if isinstance(data, bytes) else data.encode())

    for path in ["lean-toolchain", "lake-manifest.json", "lean-report-inputs.json",
                 "Meta/ci-cache-paths.json", "Meta/FILEMAP.toml"]:
        write(path, host(path))
    if minimal:
        write("lakefile.toml", 'name = "checkpoint"\n[[lean_lib]]\nname = "D5"\n')
        write("Reg/lakefile.toml", 'name = "reg"\nbuildDir = "../.lake/build/reg"\n')
        for p, name in [("tools/lean-inspector-reg", "inspectorReg"),
                        ("tools/lean-inspector-interface", "leanInspectorInterface")]:
            write(p + "/lakefile.toml", f'name = "{name}"\nbuildDir = "../../.lake/build/{name}"\n')
    else:
        for path in ["lakefile.toml", "Reg/lakefile.toml", "Reg/lake-manifest.json", ".gitignore", "Makefile",
                     "global.json", "Meta/lean-build-workspace/mise.toml",
                     ".config/mise/conf.d/reg-interface.toml", ".config/mise/conf.d/reg-workspace.toml",
                     ".github/scripts/install-tools.py"]:
            write(path, host(path))
        if aggregate:
            write("Meta/tools-release.json", host("Meta/tools-release.json"))
        for package in json.loads((app / "Reg/lake-manifest.json").read_bytes())["packages"]:
            if package.get("type") == "git":
                package_checkout(app, package)
    for n in ["Fixture", "Second"]:
        write(f"D5/{n}.lean", f"theorem checkpoint_{n} : (5 : Nat) + 3 = 8 := rfl\n")
    subprocess.run(["git", "init", "-q", app], check=True)
    git(app, "add", "-A")
    git(app, "-c", "user.name=Fixture", "-c", "user.email=fixture@localhost",
        "-c", "commit.gpgsign=false", "commit", "-qm", "Synthetic bounded checkpoint sidecar")
    products = {}
    for n in ["Fixture", "Second"]:
        target = app / f".lake/build/lib/lean/D5/{n}.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["lean", "-o", target, f"D5/{n}.lean"], cwd=app, check=True)
        products[n] = target.read_bytes()
        target.unlink()
    return app, write, products


def matrix(work, app, write, products, coexist=False, registered=False, minimal=False):
    temp = work / "runner"
    temp.mkdir()
    ref = "refs/heads/integration-ci-checkpoint-fixture-tests"
    repo_name = "the-omega-institute/trureturing"
    sha_commit = git(app, "rev-parse", "HEAD")
    base = isolated_env(app, work) | {
        "GITHUB_REPOSITORY": repo_name, "GITHUB_REF": ref, "GITHUB_REF_PROTECTED": "true",
        "GITHUB_EVENT_NAME": "workflow_dispatch", "GITHUB_WORKFLOW_REF": repo_name + "/.github/workflows/ci-publication-verify.yml@" + ref,
        "STRATALINT_CACHE_SOURCE_VALIDATED": "true", "STRATALINT_CACHE_SOURCE_REF": ref,
        "STRATALINT_CACHE_SOURCE_COMMIT": sha_commit, "STRATALINT_CACHE_CHECKED_OUT_SHA": sha_commit,
        "GITHUB_RUN_ID": "17", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_WORKSPACE": str(app),
        "STRATALINT_CACHE_WRITES": "true", "STRATALINT_SHARD_VERIFICATION": "release-none",
        "RUNNER_TEMP": str(temp), "ANCHOR": sha_commit, "RESUMED": "0", "PREVIOUS_RUN": "17",
        "PREVIOUS_ATTEMPT": "1", "PYTHONDONTWRITEBYTECODE": "1",
    }
    out, inp = temp / "lean-release-checkpoint-out", temp / "lean-release-checkpoint-in"
    one = app / ".lake/build/lib/lean/D5/Fixture.olean"
    two = app / ".lake/build/lib/lean/D5/Second.olean"
    rows = {}

    def step(label, which, engine, updates=None, success=True):
        dest = work / (label + ".out")
        p = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", COMMANDS[engine][which]],
                           env=base | {"GITHUB_OUTPUT": str(dest)} | (updates or {}),
                           cwd=app, text=True, capture_output=True, timeout=180)
        rows[label] = {"exit": p.returncode, "outputs": dest.read_text() if dest.exists() else ""}
        if p.returncode:
            rows[label]["diagnostic"] = (p.stderr + p.stdout)[-400:]
        print(f"{work.name} {label} exit={p.returncode}", flush=True)
        if (p.returncode == 0) != success:
            raise RuntimeError((label, rows[label], p.stdout[-1000:], p.stderr[-1500:]))
        if not success:
            assert rows[label]["outputs"] == "", label

    def resolve_pin(pin):
        folder = app/Path(profile).parent
        scoped = base | {"MISE_OVERRIDE_CONFIG_FILENAMES":"mise.toml",
                         "MISE_CEILING_PATHS":str(folder.parent),
                         "MISE_TRUSTED_CONFIG_PATHS":str(app)}
        binary = Path(subprocess.check_output(
            ["mise","-C",folder,"which","trureturing-compiler-publication","--tool",TOOL],
            cwd=app,env=scoped,text=True).strip()).resolve()
        assert binary.is_file()
        table = tomllib.loads(pin.decode())["tools"][TOOL]["platforms"]
        platform_key = "macos-arm64" if platform.system()=="Darwin" else "linux-arm64"
        asset = table[platform_key]
        runner = "macos-26" if platform.system()=="Darwin" else "ubuntu-24.04-arm"
        label = "candidate" if pin == host(profile, CONFIG["head"]) else "rollback"
        expected = CONFIG["artifacts"][runner][label]
        assert asset["checksum"] == "sha256:" + expected["archive"]
        assert sha(binary) == expected["binary"]
        return str(binary), sha(binary)

    def input_from(checkpoint):
        shutil.rmtree(inp, ignore_errors=True)
        shutil.copytree(checkpoint, inp)

    def reset_build():
        one.unlink(missing_ok=True)
        two.unlink(missing_ok=True)

    reg_evidence = {}
    if not minimal:
        reg_evidence = prepare_reg(app, work, base)
        if coexist:
            subprocess.run([sys.executable, ".github/scripts/install-tools.py", "--archive", aggregate_archive],
                           cwd=app, env=base, check=True)
        elif registered:
            # Use the independently shipped native runtime's normal scoped build.
            # The fixture's real Lean module is bounded and has no imports.
            runtime = install_asset(app, base, "Meta/lean-build-workspace", RUNTIME,
                                    "trureturing-compiled-judge-runtime")
            subprocess.run([runtime, "--host-root", app, "build", "D5.Fixture"], cwd=app,
                           env=base | {"STRATALINT_ACCEPT_COLD_BUILD":"1"}, check=True, timeout=240)
            reg_evidence["runtime_binary"] = sha(runtime)
            owner = install_asset(app, base, REG_CONFIG, "http:trureturing-reg-workspace",
                                  "trureturing-reg-workspace", "reg-workspace.toml")
            reg_evidence["workspace_check"] = json.loads(subprocess.check_output([owner,"check",app],cwd=app,env=base))
            # The historical reader discovers an ignored source tree through Git.
            # Use an index-only projection of those same independently installed bytes.
            git(app, "add", "-f", "tools/lean-inspector", "tools/lean-inspector-interface", "tools/lean-inspector-reg")
            (app/"tools/scripts").rename(work/"registered-scripts")
            with tarfile.open(historical) as archive:
                for member in archive:
                    if member.name.startswith("tools/scripts/") and member.isfile():
                        write(member.name, archive.extractfile(member).read())
            shutil.rmtree(app/".lake/build", ignore_errors=True)
            one.parent.mkdir(parents=True, exist_ok=True)
    original_path = work / "original-checkpoint"
    candidate_path = work / "candidate-checkpoint"
    follow = work / "followup"
    one.write_bytes(products["Fixture"])
    step("original-pack", "checkpoint", "original")
    out.rename(original_path)
    original_tree = tree(original_path)
    index = json.loads((original_path / "index.json").read_bytes())
    assert len(index["entries"]) > 0
    reset_build()
    input_from(original_path)
    step("original-restore", "resumed", "original", {"GITHUB_RUN_ATTEMPT": "2"})
    assert one.read_bytes() == products["Fixture"]
    two.write_bytes(products["Second"])
    step("original-followon-pack", "checkpoint", "original", {
        "GITHUB_RUN_ATTEMPT": "2", "RESUMED": rows["original-restore"]["outputs"].strip().split("=")[1]})
    reference_follow = work / "original-followon"
    out.rename(reference_follow)
    reset_build()
    input_from(reference_follow)
    step("original-resume-followon", "resumed", "original", {"GITHUB_RUN_ATTEMPT":"3", "PREVIOUS_ATTEMPT":"2"})
    assert one.read_bytes() == products["Fixture"] and two.read_bytes() == products["Second"]
    step("original-partial-pack", "checkpoint", "original", {"STRATALINT_SHARD_VERIFICATION":"release-partial", "GITHUB_EVENT_NAME":"push"})
    reference_partial = work / "original-partial"
    out.rename(reference_partial)
    reset_build()
    input_from(reference_partial)
    step("original-partial-restore", "resumed", "original", {"STRATALINT_SHARD_VERIFICATION":"release-partial",
                "GITHUB_EVENT_NAME":"push","GITHUB_RUN_ATTEMPT":"2"})
    assert one.read_bytes() == products["Fixture"] and two.read_bytes() == products["Second"]
    reset_build()
    input_from(original_path)
    step("original-wrong-attempt", "resumed", "original", success=False)
    step("original-wrong-mode", "resumed", "original", {"STRATALINT_SHARD_VERIFICATION":"release-partial","GITHUB_RUN_ID":"18"}, False)
    step("original-followup", "resumed", "original", {"GITHUB_RUN_ID":"18"})
    assert one.read_bytes() == products["Fixture"] and not two.exists()
    reset_build()
    input_from(original_path)
    next((inp/"payload").glob("*.tar.gz")).write_bytes(b"damaged")
    step("original-corruption","resumed","original",{"GITHUB_RUN_ATTEMPT":"2"},False)
    assert not one.exists()
    input_from(original_path)
    step("original-before","resumed","original",{"GITHUB_RUN_ATTEMPT":"2"})

    if registered:
        git(app, "rm", "-r", "--cached", "-f", "tools")
        shutil.rmtree(app/"tools/scripts")
        (work/"registered-scripts").rename(app/"tools/scripts")
    if minimal:
        # Keep only the fixture's Lake source configuration, NO host wire scripts.
        shutil.rmtree(app / "tools/scripts", ignore_errors=True)
    new_pin = host(profile, CONFIG["head"])
    write(profile,new_pin)
    assert not (Path(base["MISE_DATA_DIR"])/"installs/http-trureturing-compiler-cache").exists()
    if coexist or registered:
        # A stale/malformed host script must never be selected by the component.
        write("tools/scripts/worktree/lean_actions_shards.py", "raise RuntimeError('host aggregate script selected')\n")
    else:
        assert not (app / "Meta/tools-release.json").exists()
    step("candidate-pack", "checkpoint", "candidate")
    binary, binary_hash = resolve_pin(new_pin)
    out.rename(candidate_path)
    if tree(candidate_path) != original_tree:
        actual = json.loads((candidate_path / "index.json").read_bytes())
        differences = {key: [len(index[key]) if isinstance(index[key], dict) else index[key],
                             len(actual[key]) if isinstance(actual[key], dict) else actual[key]]
                       for key in index if actual[key] != index[key]}
        raise AssertionError((differences, tree(candidate_path), original_tree))
    assert rows["candidate-pack"] == rows["original-pack"]
    reset_build()
    input_from(original_path)
    step("wrong-attempt", "resumed", "candidate", success=False)
    assert not one.exists() and (inp / "payload").exists()
    step("candidate-restore-original", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2"})
    assert rows["candidate-restore-original"] == rows["original-restore"]
    assert one.read_bytes() == products["Fixture"] and not (inp / "payload").exists()
    # A resumed attempt may now add compiler material and retain the prior layout.
    two.write_bytes(products["Second"])
    step("candidate-followon-pack", "checkpoint", "candidate", {
        "GITHUB_RUN_ATTEMPT": "2", "RESUMED": rows["candidate-restore-original"]["outputs"].strip().split("=")[1]})
    out.rename(follow)
    assert tree(follow) == tree(reference_follow)
    assert rows["candidate-followon-pack"] == rows["original-followon-pack"]
    following = json.loads((follow / "index.json").read_bytes())
    assert following["layout"] == index["layout"] and following["owner"]["attempt"] == "2"
    reset_build()
    input_from(follow)
    step("resume-followon", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "3", "PREVIOUS_ATTEMPT": "2"})
    assert one.read_bytes() == products["Fixture"] and two.read_bytes() == products["Second"]

    # Release-partial is an independent wire scenario and push authority is
    # valid for an earlier attempt of the same run.
    shutil.rmtree(out, ignore_errors=True)
    step("partial-pack", "checkpoint", "candidate", {"STRATALINT_SHARD_VERIFICATION": "release-partial",
                                                        "GITHUB_EVENT_NAME": "push"})
    partial_path = work / "partial"
    out.rename(partial_path)
    assert tree(partial_path)==tree(reference_partial)
    assert rows["partial-pack"] == rows["original-partial-pack"]
    reset_build()
    input_from(partial_path)
    step("partial-restore", "resumed", "candidate", {"STRATALINT_SHARD_VERIFICATION": "release-partial",
                                                      "GITHUB_EVENT_NAME": "push", "GITHUB_RUN_ATTEMPT": "2"})
    assert one.read_bytes() == products["Fixture"] and two.read_bytes() == products["Second"]
    reset_build()
    input_from(original_path)
    step("wrong-mode", "resumed", "candidate", {"STRATALINT_SHARD_VERIFICATION": "release-partial", "GITHUB_RUN_ID": "18"}, False)
    assert not one.exists()
    step("followup-push-rejected", "resumed", "candidate", {"GITHUB_EVENT_NAME": "push", "GITHUB_RUN_ID": "18"}, False)
    step("followup-dispatch", "resumed", "candidate", {"GITHUB_RUN_ID": "18"})
    assert one.read_bytes() == products["Fixture"]
    reset_build()
    input_from(original_path)
    step("unprotected", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2", "GITHUB_REF_PROTECTED": "false"}, False)
    step("invalid-source", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2", "STRATALINT_CACHE_CHECKED_OUT_SHA": "a"*40}, False)
    step("wrong-owner", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2", "PREVIOUS_RUN": "19"}, False)
    one.write_bytes(b"local compiler state")
    original_local = one.read_bytes()
    path = next((inp / "payload").glob("*.tar.gz"))
    path.write_bytes(b"damaged")
    step("corruption", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2"}, False)
    assert one.read_bytes() == original_local
    input_from(original_path)
    next((inp / "payload").glob("*.tar.gz")).unlink()
    step("missing-payload", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2"}, False)
    assert one.read_bytes() == original_local
    input_from(original_path)
    # A conflicting destination must leave existing contents and the inputs intact.
    one.unlink()
    one.mkdir()
    (one / "local").write_bytes(b"local")
    step("destination-conflict", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2"}, False)
    assert (one / "local").read_bytes() == b"local" and (inp / "payload").exists()
    shutil.rmtree(one)
    if coexist or registered:
        lock = app / "build/tools-releases/install.lock"
        with lock.open("a") as stream:
            fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            step("aggregate-lock-held-restore", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2"}, False)
            step("aggregate-lock-held-pack", "checkpoint", "candidate", success=False)
        assert not one.exists() and not out.exists()
    if minimal:
        # Pause the Lake header read at the real subprocess boundary. The socket
        # gives the test a completion event before interrupting the shell group.
        shim = work / "cancel-bin"
        shim.mkdir()
        socket_path = work / "cancel.sock"
        # Unix socket paths are bounded on macOS, so use a short private path.
        with TemporaryDirectory(prefix="checkpoint-cancel-") as short:
            socket_path = Path(short) / "ready"
            wrapper = shim / "lean"
            wrapper.write_text(f"#!{sys.executable}\n"
                               "import socket\n"
                               f"s=socket.socket(socket.AF_UNIX); s.connect({str(socket_path)!r})\n"
                               "s.sendall(b'ready'); s.recv(1)\n")
            wrapper.chmod(0o755)
            cancel_out = work / "cancelled.out"
            one.write_bytes(products["Fixture"])
            with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as event:
                event.bind(str(socket_path))
                event.listen(1)
                event.settimeout(20)
                proc = subprocess.Popen(["bash", "-e", "-o", "pipefail", "-c", COMMANDS["candidate"]["checkpoint"]],
                                        env=base | {"PATH": str(shim) + os.pathsep + base["PATH"],
                                                    "GITHUB_OUTPUT": str(cancel_out)},
                                        cwd=app, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
                try:
                    connection, _ = event.accept()
                    with connection:
                        assert connection.recv(5) == b"ready"
                        os.killpg(proc.pid, signal.SIGINT)
                    proc.communicate(timeout=20)
                finally:
                    if proc.returncode is None:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.communicate()
            assert proc.returncode != 0 and not out.exists() and not cancel_out.exists()
            rows["cancelled-pack"] = {"exit": proc.returncode, "outputs": ""}
        step("cancelled-pack-retry", "checkpoint", "candidate")
        assert tree(out) == original_tree
        shutil.rmtree(out)
        reset_build()
    before = tree(inp)
    previous_pin = (app / profile).read_bytes()
    assert previous_pin == host(profile, CONFIG["head"])
    before_sources = git(app, "status", "--porcelain")
    old_pin = host(profile, CONFIG["pin_rollback"])
    write(profile,old_pin)
    step("old-pin-restore", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2"}, False)
    step("old-pin-pack", "checkpoint", "candidate", success=False)
    old_binary, old_hash = resolve_pin(old_pin)
    assert old_hash != binary_hash
    for label in ("old-pin-restore","old-pin-pack"):
        assert "usage: trureturing-compiler-publication" in rows[label]["diagnostic"], rows[label]
    assert not one.exists() and not out.exists()
    assert tree(inp) == before and git(app,"status","--porcelain")==before_sources
    write(profile,new_pin)
    assert (app/profile).read_bytes()==previous_pin
    step("restored-pin-restore", "resumed", "candidate", {"GITHUB_RUN_ATTEMPT": "2"})
    step("restored-pin-pack", "checkpoint", "candidate")
    restored_binary, restored_hash = resolve_pin(new_pin)
    assert restored_hash == binary_hash
    assert one.read_bytes() == products["Fixture"] and tree(out) == original_tree
    return {"rows": rows, "checkpoint": original_tree, "fixture_commit": sha_commit,
            "candidate_binary": binary_hash, "old_binary": old_hash, "coexist": coexist, "reg": reg_evidence,
            "followon_checkpoint": tree(follow), "partial_checkpoint": tree(partial_path),
            "reference_followon": tree(reference_follow), "reference_partial": tree(reference_partial),
            "entry_auto_installed": True}


def verify(config, report, path, runner, run):
    assert report["workflow"] == run and report["runner"] == runner
    assert report["candidate"] == config["head"] and report["rollback"] == config["pin_rollback"]
    assert report["source"] == config["publication"]["source"]
    assert set(report["cases"]) == {"independent", "coexist", "registered"}
    for label, group in report["cases"].items():
        rows = group["rows"]
        assert len(rows) >= 32 and group["checkpoint"] and group["entry_auto_installed"]
        assert group["followon_checkpoint"] == group["reference_followon"]
        assert group["partial_checkpoint"] == group["reference_partial"]
        assert group["candidate_binary"] == config["artifacts"][runner]["candidate"]["binary"]
        assert group["old_binary"] == config["artifacts"][runner]["rollback"]["binary"]
        assert rows["original-pack"] == rows["candidate-pack"] == rows["restored-pin-pack"]
        assert rows["original-restore"] == rows["candidate-restore-original"] == rows["restored-pin-restore"]
        assert rows["original-followon-pack"] == rows["candidate-followon-pack"]
        assert rows["original-resume-followon"] == rows["resume-followon"]
        assert rows["original-partial-pack"] == rows["partial-pack"]
        assert rows["original-partial-restore"] == rows["partial-restore"]
        for key in ("old-pin-restore","old-pin-pack"):
            assert "usage: trureturing-compiler-publication" in rows[key]["diagnostic"]
        if label in ("coexist", "registered"):
            assert rows["aggregate-lock-held-restore"]["exit"] != 0
            assert rows["aggregate-lock-held-pack"]["exit"] != 0
        if label == "independent":
            assert rows["cancelled-pack"]["exit"] != 0 and rows["cancelled-pack-retry"]["exit"] == 0
        for key in ("old-pin-restore", "old-pin-pack", "corruption", "wrong-mode", "wrong-attempt",
                    "destination-conflict", "missing-payload", "invalid-source"):
            assert rows[key]["exit"] != 0 and rows[key]["outputs"] == ""
        for key in ("original-pack","original-restore","candidate-pack","candidate-restore-original",
                    "candidate-followon-pack","resume-followon","restored-pin-restore","restored-pin-pack"):
            assert rows[key]["exit"] == 0 and rows[key]["outputs"].startswith("available=")
        if label != "independent":
            assert group["reg"]["binding"]["sources"]
        if label == "registered":
            assert group["reg"]["runtime_binary"] and group["reg"]["workspace_check"]

def main():
    global REPO, CONFIG, LOCAL, COMMANDS, historical, aggregate_archive
    parser = argparse.ArgumentParser()
    parser.add_argument("config", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("repository", type=Path)
    parser.add_argument("--local", type=Path)
    parser.add_argument("--case", choices=("independent","coexist","registered"))
    args = parser.parse_args()
    CONFIG = json.loads(args.config.read_bytes())
    REPO = args.repository.resolve()
    LOCAL = args.local.resolve() if args.local else None
    assert sys.version_info >= (3,12)
    assert bodies(host(action, HISTORICAL)) == bodies(host(action)) == CONFIG["old_blocks"]
    assert bodies(host(action, CONFIG["head"])) == CONFIG["candidate_blocks"]
    assert host(profile, CONFIG["head"]) != host(profile, CONFIG["pin_rollback"])
    COMMANDS = {"original": CONFIG["old_blocks"], "candidate": CONFIG["candidate_blocks"]}
    out = args.results.resolve()
    out.mkdir(parents=True, exist_ok=True)
    (out/"config.json").write_bytes(args.config.read_bytes())
    runner = "macos-26" if platform.system()=="Darwin" else "ubuntu-24.04-arm"
    with TemporaryDirectory(prefix="release-checkpoint-", dir=os.environ.get("RUNNER_TEMP")) as tmp:
        root = Path(tmp)
        pin = json.loads(host("Meta/tools-release.json", HISTORICAL))
        historical = root / "aggregate.tar.gz"
        if LOCAL:
            shutil.copyfile(LOCAL / "assets/historical-tools.tar.gz", historical)
            assert sha(historical) == pin["sha256"]
        else:
            download("https://github.com/the-omega-institute/trureturing-tools/releases/download/"+pin["version"]+"/trureturing-tools.tar.gz",
                     historical, pin["sha256"])
        actual = json.loads(host("Meta/tools-release.json"))
        aggregate_archive = historical
        if actual != pin:
            aggregate_archive = root / "current-aggregate.tar.gz"
            download("https://github.com/the-omega-institute/trureturing-tools/releases/download/"+actual["version"]+"/trureturing-tools.tar.gz",
                     aggregate_archive, actual["sha256"])
        results = {}
        for label in ("independent","coexist","registered"):
            if args.case and label != args.case:
                continue
            work = root / label
            work.mkdir()
            minimal = label=="independent"
            app, write, products = fixture(work, registered=label=="registered", aggregate=label=="coexist", minimal=minimal)
            if minimal:
                with tarfile.open(historical) as archive:
                    for member in archive:
                        if member.name.startswith("tools/scripts/") and member.isfile():
                            write(member.name, archive.extractfile(member).read())
            results[label] = matrix(work, app, write, products, coexist=label=="coexist", registered=label=="registered", minimal=minimal)
            print(label, len(results[label]["rows"]), flush=True)
        report = dict(candidate=CONFIG["head"], rollback=CONFIG["pin_rollback"],
                      source=CONFIG["publication"]["source"], runner=runner,
                      workflow={"run_id":os.environ.get("GITHUB_RUN_ID"),"run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
                                "sha":os.environ.get("GITHUB_SHA")}, cases=results)
        (out/"results.json").write_text(json.dumps(report,indent=2)+"\n")
        if not args.case and not LOCAL:
            verify(CONFIG, report, out, runner, report["workflow"])

if __name__ == "__main__":
    main()
