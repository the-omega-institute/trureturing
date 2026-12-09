"""Run both real installed OpenProblem entry points with an isolated carrier."""
import argparse
from contextlib import contextmanager
import functools
import hashlib
import http.server
import json
import os
from pathlib import Path
import platform
import select
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
from threading import Thread
import tomllib
from urllib.request import urlopen

from host_change import (CLAUDE, INSTALLER, LOCK, NATIVE, PROFILE, PROGRAM, SPEC,
                         argv_for, bad_profile, profile)

PIPELINE = Path("tools/scripts/agent/openproblem/pipeline")
DOC = Path("tools/scripts/agent/openproblem/README.md")
LEGACY = Path("tools/scripts/agent/nyx/nyx.py")
NYX_TEST = LEGACY.with_name("test_nyx.py")
VERBS = ("gptpro-search", "gptpro-queue")
OUTPUTS = ("", ".status.json", ".request.json", ".stream", ".stderr")
ADMISSION = Path("Meta/current-admission/mise.toml")


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def put(path, value, executable=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(value.encode() if isinstance(value, str) else value)
    if executable:
        path.chmod(0o755)
    return path


def downloaded(url, dest, expected):
    with urlopen(url, timeout=90) as response, dest.open("wb") as output:
        shutil.copyfileobj(response, output)
    assert digest(dest) == expected
    return dest


def architecture():
    return {"arm64": "aarch64"}.get(platform.machine(), platform.machine())


class Probe:
    def __init__(self, tmp, host, out):
        self.host, self.out = host, out
        self.caller = tmp / "unrelated caller with spaces"
        self.fake = self.caller / "controlled carrier"
        self.fake.mkdir(parents=True)
        self.scratch = self.caller / "scratch data"
        self.queue = self.caller / "queue file"
        self.state = self.caller / "state data"
        binpath = tmp / "fixture-bin"
        binpath.mkdir()
        for name in ("git", "mise"):
            (binpath / name).symlink_to(Path(shutil.which(name)).resolve())
        (binpath / "python3").symlink_to(Path(sys.executable).resolve())
        put(binpath / "gh", """#!/bin/bash
[[ "$1 $2 $3 $4" = 'issue list --state open' ]] || exit 97
printf '%s\n' '#123 Preregistration arXiv:2612.00001'
""", True)
        put(binpath / "nyxid", '#!/bin/sh\ntouch "$FAKE_DIR/forbidden"; exit 97\n', True)
        put(binpath / PROGRAM, '#!/bin/sh\ntouch "$FAKE_DIR/unpinned"; exit 97\n', True)
        store = tmp / "mise isolated"
        self.env = {
            "PATH": str(binpath) + ":" + os.defpath, "TMPDIR": str(tmp), "NO_COLOR": "1",
            "HOME": str(tmp), "XDG_STATE_HOME": str(tmp / "xdg-state"),
            "XDG_CONFIG_HOME": str(tmp / "xdg-config"), "MISE_DATA_DIR": str(store / "data"),
            "MISE_CACHE_DIR": str(store / "cache"), "MISE_STATE_DIR": str(store / "state"),
            "MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_CEILING_PATHS": str(host.parent),
            "MISE_YES": "1", "MISE_OFFLINE": "0", "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_ALLOW_PROTOCOL": "file",
            "PYTHONDONTWRITEBYTECODE": "1", "NYX_RECONNECT_ATTEMPTS": "0",
            "FAKE_DIR": str(self.fake), "OP_LOCK_ROUNDS": "1", "OP_POLL_SECONDS": "0",
            "OP_SCRATCH": "./scratch data", "OP_STATE": "./state data", "SSHX_HOME": "./seat data",
            "OP_SEARCH_SELECTION": "./selection block.md", "OP_SEARCH_EXCLUSIONS": "./exclusions block.md",
            "OP_GPTPRO_QUEUE": "./queue file", "OP_REVIEW_PREPARE": "./review prepare",
        }
        put(self.caller / PROFILE, "This caller must never supply the selected profile")
        put(self.caller / "selection block.md", "selection fixture")
        put(self.caller / "exclusions block.md", "exclusions fixture")
        put(self.caller / "review prepare",
            '#!/bin/bash\nprintf "review %s %s %s %s\\n" "$1" "$2" "$3" "$4" > "$5"\n', True)
        self.results = {}

    def load_carrier(self):
        import runpy
        self.original = runpy.run_path(str(self.host / NYX_TEST))
        carrier = self.original["FAKE_NYXID"]
        gate = """
    fifo = os.environ.get("CANCEL_READY")
    if fifo:
        assert (Path(os.environ["OP_STATE"]) / "gptpro.lock").is_dir()
        with open(fifo, "w") as ready:
            ready.write("ready\\n")
        import signal
        signal.pause()
"""
        marker = "    # A non-streaming CLI"
        assert carrier.count(marker) == 1
        path = put(self.fake / "nyxid-controlled", carrier.replace(marker, gate + marker), True)
        self.env["NYX_CLI"] = "./" + str(path.relative_to(self.caller))
        put(self.fake / "listing.json", self.original["listing"](("first", True, 4), ("selected", True, 6)))
        put(self.fake / "stream.sse", self.original["GOOD_STREAM"])

    def call(self, label, argv, expected=0, *, cwd=None, env=None):
        status = subprocess.run(argv, cwd=cwd or self.caller, env=self.env | (env or {}),
                                capture_output=True, timeout=180)
        put(self.out / (label + ".stdout"), status.stdout)
        put(self.out / (label + ".stderr"), status.stderr)
        self.results[label] = {"exit": status.returncode, "argv": list(map(str, argv))}
        assert status.returncode == expected, (label, status.returncode, status.stdout, status.stderr)
        return status

    def argv(self, verb, *args):
        return ["/bin/bash", self.host / PIPELINE / (verb + ".sh"), *args]

    def reset(self):
        for pattern in ("calls.jsonl", "request.seen", "chat.*", "stream.*.sse"):
            for path in self.fake.glob(pattern):
                path.unlink()

    def routes(self, count):
        calls = [json.loads(line) for line in (self.fake / "calls.jsonl").read_text().splitlines()]
        assert len(calls) == count * 2, calls
        for i in range(0, len(calls), 2):
            assert calls[i]["argv"] == self.original["POOLS_ROUTE"]
            assert calls[i + 1]["argv"][:-1] == self.original["CHAT_ROUTE"]
            assert calls[i + 1]["argv"][-1].startswith("@")
            assert calls[i]["cwd"] == calls[i + 1]["cwd"]

    def result(self, label, name, success=True):
        base = self.scratch / "results" / name
        files = {suffix: base.with_name(base.name + suffix) for suffix in OUTPUTS}
        assert files[""].is_file() == success
        status = json.loads(files[".status.json"].read_bytes())
        assert status["status"] == ("COMPLETE" if success else "NOT_COMPLETE")
        assert status["pool"] == "selected"
        if success:
            assert files[""].read_text() == "Hello, world."
        for suffix, path in files.items():
            if path.exists():
                put(self.out / label / (name + suffix), path.read_bytes())
        return digest(files[""]) if success else None

    def business(self, label):
        self.reset()
        search = self.call(label + "-search", self.argv("gptpro-search", label, "quick", "2612"))
        assert search.stdout.rstrip().endswith(b"NYX_OK")
        brief = self.scratch / "briefs" / f"gptpro-search-{label}.md"
        text = brief.read_text()
        assert all(token in text for token in ("selection fixture", "exclusions fixture", "#123 2612.00001"))
        assert json.loads((self.fake / "request.seen").read_bytes())["messages"][0]["content"] == text
        self.routes(1)
        search_sha = self.result(label, f"gptpro-search-{label}.out")
        self.reset()
        put(self.queue, "lane quality 1 123\nnext architecture 2 124\n")
        first = self.call(label + "-queue", self.argv("gptpro-queue"))
        assert first.stdout.count(b"NYX_SEAT_OK") == 2 and first.stdout.rstrip().endswith(b"QUEUE_EMPTY")
        assert not self.queue.read_bytes()
        assert self.call(label + "-empty", self.argv("gptpro-queue")).stdout == b"QUEUE_EMPTY\n"
        self.routes(2)
        return [search_sha, *[self.result(label, name) for name in
                              ("review-lane-quality-r1.out", "review-next-architecture-r2.out")]]

    def retry(self):
        self.reset()
        put(self.queue, "retry quality 7 123\n")
        put(self.fake / "stream.1.sse", self.original["sse"]({"error": {"message": "queue rejected"}}))
        failure = self.call("queue-failed", self.argv("gptpro-queue"), 1)
        assert b"QUEUE_DONE retry quality 7 123 rc=1" in failure.stdout
        assert self.queue.read_text() == "retry quality 7 123\n"
        self.result("queue-failed", "review-retry-quality-r7.out", False)
        assert b"NYX_SEAT_OK" in self.call("queue-retry", self.argv("gptpro-queue")).stdout
        assert not self.queue.read_bytes()
        self.routes(2)
        self.result("queue-retry", "review-retry-quality-r7.out")

    def guard(self, binary_digest):
        self.reset()
        put(self.queue, "cancel quality 8 123\n")
        event = self.caller / "ready"
        os.mkfifo(event)
        fd = os.open(event, os.O_RDONLY | os.O_NONBLOCK)
        args = self.argv("gptpro-queue")
        with subprocess.Popen(args, cwd=self.caller, env=self.env | {"CANCEL_READY": str(event)},
                              start_new_session=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as child:
            try:
                ready, _, _ = select.select([fd], [], [], 30)
                assert ready and os.read(fd, 64) == b"ready\n"
                binary = self.state / "gptpro.lock/broker" / PROGRAM
                assert digest(binary) == binary_digest
                snapshot = subprocess.check_output(["/bin/ps", "-axww", "-o", "pid=,ppid=,command="])
                matching = [line for line in snapshot.splitlines() if os.fsencode(binary) in line]
                assert matching
                put(self.out / "active-broker.txt", b"\n".join(matching) + b"\n")
                busy_queue = self.call("queue-lock", self.argv("gptpro-queue"), 15)
                assert b"LOCK_TIMEOUT gptpro-queue.lock" in busy_queue.stderr
                busy_shared = self.call("shared-lock", self.argv("gptpro-search", "shared", "deep"), 15)
                assert b"LOCK_TIMEOUT gptpro.lock" in busy_shared.stdout
                busy = self.call("process-guard", self.argv("gptpro-search", "guard", "deep"), 15,
                                 env={"OP_STATE": "./other state"})
                assert b"BROKER_BUSY" in busy.stdout
            finally:
                os.close(fd)
                if child.returncode is None:
                    os.killpg(child.pid, signal.SIGTERM)
                stdout, stderr = child.communicate(timeout=15)
                put(self.out / "cancel.stdout", stdout)
                put(self.out / "cancel.stderr", stderr)
                self.results["cancel"] = {"exit": child.returncode, "argv": list(map(str, args))}
        assert child.returncode == 143 and self.queue.read_text() == "cancel quality 8 123\n"
        assert not (self.state / "gptpro.lock").exists()
        assert not (self.scratch / "gptpro-queue.lock").exists()

    def controls(self, binary_digest, installed_profile):
        assert self.business("selected")
        self.retry()
        self.guard(binary_digest)
        selection = self.host / PROFILE
        legacy = self.host / LEGACY
        held = legacy.with_suffix(".held")
        legacy.rename(held)
        try:
            selected = self.business("without-legacy")
        finally:
            held.rename(legacy)
        selection.unlink()
        try:
            assert self.business("withdrawn") == selected
        finally:
            put(selection, installed_profile)
        assert self.business("restored") == selected
        self.reset()
        put(selection, bad_profile(installed_profile))
        try:
            put(self.queue, "bad quality 3 123\n")
            for verb, args in ((VERBS[0], ("digest", "deep")), (VERBS[1], ())):
                failed = self.call("bad-" + verb, self.argv(verb, *args), 16)
                combined = (failed.stdout + failed.stderr).lower()
                name = "gptpro-search-digest" if args else "review-bad-quality-r3"
                log = self.scratch / "logs" / (name + ".log")
                assert b"checksum" in log.read_bytes().lower() and b"broker_selection_failed" in combined
                put(self.out / ("bad-" + verb + ".pipeline.log"), log.read_bytes())
            assert self.queue.read_text() == "bad quality 3 123\n"
            assert not (self.fake / "calls.jsonl").exists()
        finally:
            put(selection, installed_profile)
        assert not any((self.fake / marker).exists() for marker in ("forbidden", "unpinned"))
        return selected


@contextmanager
def local_profile(release, assets):
    handler = functools.partial(http.server.SimpleHTTPRequestHandler, directory=assets)
    with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        thread = Thread(target=server.serve_forever)
        thread.start()
        local = json.loads(json.dumps(release))
        for asset in local["files"].values():
            assert digest(assets / asset["asset"]) == asset["sha256"]
            asset["download"] = f"http://127.0.0.1:{server.server_port}/{asset['asset']}"
        try:
            yield profile(local, local=True)
        finally:
            server.shutdown()
            thread.join()


def installer(host, archive, pin, evidence, label, verify_make, rejected=None):
    argv = [sys.executable, "-I", "-B", INSTALLER, "--archive", str(archive)]
    if rejected is not None:
        stamp = host / "tools/.release-sha256"
        state = stamp.read_bytes()
        bad = subprocess.run([*argv[:-1], str(rejected)], cwd=host, capture_output=True, timeout=120)
        put(evidence / "bad-aggregate.stdout", bad.stdout)
        put(evidence / "bad-aggregate.stderr", bad.stderr)
        assert bad.returncode != 0 and b"sha-256 mismatch" in bad.stderr.lower() and stamp.read_bytes() == state, bad.stderr
    measured = subprocess.run(argv, cwd=host, capture_output=True, timeout=120)
    put(evidence / (label + "-install.stdout"), measured.stdout)
    put(evidence / (label + "-install.stderr"), measured.stderr)
    measured.check_returncode()
    assert (host / "tools/.release-sha256").read_text().strip() == pin["sha256"]
    if not verify_make:
        return {}
    subprocess.run(["git", "diff", "--quiet"], cwd=host, check=True)
    env = os.environ | {"MISE_TRUSTED_CONFIG_PATHS": str(host), "MISE_ACTIVATE_AGGRESSIVE": "1"}
    results = {}
    for route, args in (("direct", ["make", "filemap-conform"]),
                        ("registered", ["make", "ci-unit", "UNIT=filemap"])):
        measured = subprocess.run(args, cwd=host, env=env, capture_output=True, timeout=420)
        put(evidence / (label + "-" + route + ".stdout"), measured.stdout)
        put(evidence / (label + "-" + route + ".stderr"), measured.stderr)
        measured.check_returncode()
        assert not any(line.startswith(b"FILEMAP-") for line in
                       (measured.stdout + measured.stderr).splitlines())
        results[route] = {"argv": args, "exit": measured.returncode}
    return results


def historical_reader(host, archive, label, c, out, folder, platform_key):
    platform_name = "macos-arm64" if platform_key.startswith("macos") else "linux-arm64"
    recipe = tomllib.loads((host / ADMISSION).read_text())
    asset = recipe["tools"]["http:trureturing-admission"]["platforms"][platform_name]
    expected = c["historical_assets"][label][platform_key]
    assert asset["url"] == expected["url"] and asset["checksum"] == "sha256:" + expected["sha256"]
    folder.mkdir()
    package = downloaded(asset["url"], folder / "admission.tar.gz", expected["sha256"])
    with tarfile.open(package, "r:gz") as tf:
        tf.extractall(folder, members=[tf.getmember(name) for name in
                      ("managed/tools-release-members", "trureturing-admission")], filter="data")
    helper = folder / "managed/tools-release-members"
    assert digest(helper) == expected["helper"]
    with tarfile.open(archive, "r:gz") as tf:
        names, projects = [], {}
        for member in tf:
            if member.isfile():
                names.append(member.name)
                if member.name.endswith(".csproj"):
                    projects[member.name] = hashlib.sha256(tf.extractfile(member).read()).hexdigest()
    assert len(names) == len(set(names))
    pin = c["pins"][label]
    measured = subprocess.run([helper, pin["sha256"], "empty"], capture_output=True,
                              timeout=30, check=True)
    assert measured.stdout == ("\n".join(sorted(names)) + "\n").encode() and not measured.stderr
    put(out / (label + "-historical.stdout"), measured.stdout)
    projects_path = put(folder / "engineering-project-files.txt", "".join(
        f"100644\t{value}\t{name}\n" for name, value in sorted(projects.items())))
    query = {"digest": pin["sha256"], "change_count": 1, "pin_deleted": True,
             "candidate_has_release_paths": False}
    admission = subprocess.run([folder / "trureturing-admission", "protected-delta-inputs"],
                               input=json.dumps(query).encode(),
                               env=os.environ | {"TRURETURING_ENGINEERING_PROJECT_FILES": str(projects_path)},
                               capture_output=True, timeout=30, check=True)
    answer = json.loads(admission.stdout)
    assert not admission.stderr and answer["paths"] == sorted(names) and answer["projects"] == projects
    put(out / (label + "-admission.stdout"), admission.stdout)
    return hashlib.sha256(measured.stdout).hexdigest()


def exercise(c, host, out, archives, assets=None):
    out.mkdir(parents=True)
    raw_profile = profile(c["release"])
    platform_key = ("macos" if platform.system() == "Darwin" else "linux") + "-" + architecture()
    bin_sha = c["release"]["files"][platform_key]["executable_sha256"]
    observations = {"states": c["states"], "arch": architecture(), "runner": platform.system(),
                    "profile_sha256": hashlib.sha256(raw_profile).hexdigest(), "binary_sha256": bin_sha,
                    "archives": {}, "make": {}, "calls": {}, "outputs": {}, "historical_reader": {}}
    hosted = assets is None
    with tempfile.TemporaryDirectory(prefix="pipeline host ", dir=out.parent) as folder:
        for label in ("before", "after"):
            if hosted:
                subprocess.run(["git", "switch", "--detach", c["states"][label]], cwd=host, check=True)
            pin = c["pins"][label]
            if not hosted:
                put(host / LOCK, json.dumps(pin))
                put(host / PROFILE, raw_profile)
            assert json.loads((host / LOCK).read_bytes()) == pin
            assert (host / PROFILE).read_bytes() == raw_profile
            archive = archives[label]
            assert digest(archive) == pin["sha256"]
            observations["archives"][label] = pin["sha256"]
            observations["make"][label] = installer(
                host, archive, pin, out, label, hosted, archives["before"] if label == "after" else None)
            if hosted:
                observed = historical_reader(host, archive, label, c, out, Path(folder) / (label + "-history"),
                                             platform_key)
                assert observed == c["member_paths_sha256"][label]
                observations["historical_reader"][label] = observed
                if c["headroom"]:
                    declaration = json.loads((host / "Meta/headroom-input.json").read_bytes())
                    data = host / declaration["path"]
                    assert declaration["archive_sha256"] == pin["sha256"]
                    assert declaration["source"] == pin["source_sha"] and declaration["sha256"] == digest(data)
            doc = (host / DOC).read_text()
            for verb in VERBS:
                assert doc.count(f"| `pipeline/{verb}.sh` |") == 1
                expected = c["command_hashes"][label][verb]
                assert digest(host / PIPELINE / (verb + ".sh")) == expected
            own = Path(folder) / label
            own.mkdir()
            probe = Probe(own, host, out)
            probe.load_carrier()
            try:
                for verb in VERBS:
                    test = probe.call(label + "-" + verb + "-selftest", probe.argv(verb, "--selftest"))
                    assert test.stdout.rstrip().endswith(b"SELFTEST_FAILS=0")
                observations["outputs"][label] = probe.business(label) if label == "before" else None
                if label == "after":
                    if hosted:
                        observations["outputs"][label] = probe.controls(bin_sha, raw_profile)
                        pools = argv_for((host / SPEC).read_bytes(), SPEC, "pools", ())
                        for path in (CLAUDE, SPEC):
                            argv_for((host / path).read_bytes(), path, "ask", ("brief", "out"))
                        probe.call("live-pools-controlled", pools, cwd=host,
                                   env={"NYX_CLI": str(probe.fake / "nyxid-controlled")})
                    else:
                        with local_profile(c["release"], assets) as local:
                            put(host / PROFILE, local)
                            observations["outputs"][label] = probe.controls(bin_sha, local)
                            put(host / PROFILE, raw_profile)
            finally:
                observations["calls"].update(probe.results)
                put(out / "observations.json", json.dumps(observations, indent=2) + "\n")
    assert observations["outputs"]["before"] == observations["outputs"]["after"]
    put(out / "results.json", json.dumps(observations, indent=2) + "\n")
    return observations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("contract", type=Path)
    parser.add_argument("host", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    c = json.loads(args.contract.read_bytes())
    assert architecture() == "aarch64"
    with tempfile.TemporaryDirectory(dir=args.out.parent) as folder:
        archives = {name: downloaded(
            f'https://github.com/the-omega-institute/trureturing-tools/releases/download/{pin["version"]}/trureturing-tools.tar.gz',
            Path(folder) / (name + ".tar.gz"), pin["sha256"]) for name, pin in c["pins"].items()}
        exercise(c, args.host, args.out, archives)


if __name__ == "__main__":
    main()
