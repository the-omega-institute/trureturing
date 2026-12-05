"""Compare the packaged catalog opener against the measured production workflow."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASELINE = json.loads((HERE / "original.json").read_bytes())
ORDINARY = BASELINE["ordinary"]
REPO = "the-omega-institute/trureturing"
TOOL_RELEASE = "https://github.com/the-omega-institute/trureturing-tools/releases/download"
ORDINARY_PIN = {
    "version": "v0.1.1-pr.205.327.g3965a19507e1",
    "sha256": "2bdab9f67084435ec5451db6a84017f77258c4e1cf636e18e95ed0d9c915b11a",
}


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def aggregate(pin, directory, archive=None):
    if archive is None:
        archive = directory / "aggregate.tar.gz"
        subprocess.run(["curl", "-fLsS", f"{TOOL_RELEASE}/{pin['version']}/trureturing-tools.tar.gz",
                        "-o", archive], check=True)
    assert digest(archive) == pin["sha256"], "wrong historical tools archive"
    with tarfile.open(archive) as source:
        source.extractall(directory, filter="data")
    return directory / "tools"


def cases(source):
    tag = "lean-modules-" + source
    regular = dict(tag_name=tag, id=1, draft=False, prerelease=False, assets=[])
    nf = [404, {"status": "404"}]
    deny = [403, {"status": "403", "message": "denied"}]
    conflict = [422, {"status": "422", "message": "occupied"}]
    ok = [200, regular]
    return {
        "regular-existing": [ok],
        "new": [nf, [201, regular]],
        "concurrent-create": [nf, conflict, ok],
        "create-rejected": [nf, conflict, nf],
        "unreadable": [deny],
        "reread-denied": [nf, conflict, deny],
        "wrong-tag": [[200, regular | {"tag_name": tag + "-part-2"}]],
        "draft": [[200, regular | {"draft": True}]],
        "prerelease": [[200, regular | {"prerelease": True}]],
        "transient": [[503, {"status": "503"}], ok],
    }


def diagnostic(stderr):
    progress = []
    error = None
    note = None
    for line in stderr.splitlines():
        if " stderr: " in line:
            error = line.split(" stderr: ", 1)[1]
        elif line.startswith("ValueError: unexpected module Release: "):
            error = line.removeprefix("ValueError: ")
        elif line.startswith(("HTTP ", "unexpected module Release:")):
            error = line
        elif line.startswith(("Retrying GET ", "GitHub rate limit:")):
            progress.append(line)
        elif line.startswith("No release for "):
            note = line
    return progress + ([error] if error else []) + ([note] if note else [])



def fixture_run(command, work, sequence, *, budget="21600", profile=None):
    trace = work / "catalog-requests.jsonl"
    trace.unlink(missing_ok=True)
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("GIT_CONFIG") and key not in
           ("GIT_DIR", "GIT_WORK_TREE", "PYTHONHOME", "STRATALINT_CACHE_REPO")}
    env.update({
        "GITHUB_WORKSPACE": str(work),
        "GH_TOKEN": "local-fixture", "GITHUB_TOKEN": "local-fixture",
        "STRATALINT_CACHE_REPO": REPO,
        "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS": budget,
        "PYTHONPATH": str(HERE / "transport"), "PYTHONDONTWRITEBYTECODE": "1",
        "CATALOG_TRACE": str(trace), "CATALOG_RESPONSES": json.dumps(sequence),
        "PATH": str(Path(sys.executable).parent) + os.pathsep + env["PATH"],
    })
    if profile:
        env["MISE_TRUSTED_CONFIG_PATHS"] = str(profile)
        env["MISE_CEILING_PATHS"] = str(profile.parent.parent)
    result = subprocess.run(command, cwd=work, env=env, text=True, capture_output=True, timeout=55)
    raw = [json.loads(line) for line in trace.read_text().splitlines()] if trace.exists() else []
    for request in raw:
        payload = request.pop("wire")
        expected = request["payload"]
        assert payload == (json.dumps(expected, sort_keys=True, separators=(",", ":"))
                           if expected is not None else None)
    return {"exit": result.returncode, "stdout": result.stdout,
            "diagnostic": diagnostic(result.stderr), "requests": raw}, result.stderr


def normalize(value, source):
    return json.loads(json.dumps(value).replace(ORDINARY, source).replace(ORDINARY[:8], source[:8]))


def check_matrix(command, work, source, profile=None):
    responses = cases(source)
    observed = []
    for recorded in BASELINE["rows"]:
        name = recorded["case"]
        want = normalize(recorded, source)
        want["diagnostic"] = diagnostic("\n".join(want["diagnostic"]))
        got, stderr = fixture_run(command, work, responses[name], profile=profile)
        got["case"] = name
        assert got == want, (name, got, want, stderr)
        observed.append(got)
    return observed


def check_resources(history, candidate, work, source):
    regular = cases(source)["regular-existing"][0]
    nf = [404, {"status": "404"}]
    unavailable = [503, {"status": "503"}]
    controls = [
        ("deadline-disallows-retry", [unavailable], "1", 1, ["GET"]),
        ("fourth-get-is-final", [[500, {}], [502, {}], [504, {}], unavailable], "15", 1,
         ["GET", "GET", "GET", "GET"]),
        ("post-unavailable-rereads", [nf, unavailable, regular], "10", 0, ["GET", "POST", "GET"]),
        ("rate-limit", [[429, {}, {"Retry-After": "1"}], regular], "10", 0, ["GET", "GET"]),
        ("body-missing", [[403, {"status": 404}], [201, regular[1]]], "10", 0, ["GET", "POST"]),
        ("http-404-with-different-status", [[404, {"status": 403}]], "10", 1, ["GET"]),
        ("invalid-created-json", [nf, [201, "<not-json>"]], "10", 1, ["GET", "POST"]),
        ("attempted-redirect", [[302, {}, {"Location": "https://example.invalid"}]], "10", 1, ["GET"]),
    ]
    for name, responses, budget, code, methods in controls:
        old, old_stderr = fixture_run(history, work, responses, budget=budget)
        new, new_stderr = fixture_run(candidate, work, responses, budget=budget)
        assert old == new and new["exit"] == code and [r["method"] for r in new["requests"]] == methods, (
            name, old, new, old_stderr, new_stderr)
    return [c[0] for c in controls]


def historical(shell=BASELINE["step"]["run"]):
    return ["bash", "-e", "-o", "pipefail", "-c", shell]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--host-objects", type=Path)
    args = parser.parse_args()
    binary = args.binary.resolve()
    with TemporaryDirectory(dir=os.environ.get("RUNNER_TEMP")) as tmp:
        work = Path(tmp)
        subprocess.run(["git", "init", "-q", work], check=True)
        if args.host_objects:
            (work / ".git/objects/info/alternates").write_text(str(args.host_objects.resolve()) + "\n")
        else:
            subprocess.run(["git", "-C", work, "fetch", "-q", "--depth=1", "--filter=tree:0", "--no-tags",
                            f"https://github.com/{REPO}.git", ORDINARY], check=True)
        (work / ".git/HEAD").write_text(ORDINARY + "\n")
        assert subprocess.check_output(["git", "-C", work, "cat-file", "-t", "HEAD"], text=True).strip() == "commit"
        tools = aggregate(ORDINARY_PIN, work, args.archive)
        assert digest(tools / "scripts/worktree/lean_module_remote.py") == BASELINE["source_sha256"]
        history = historical()
        check_matrix(history, work, ORDINARY)
        candidate = [binary, "open-release-catalog", "--repository", work]
        check_matrix(candidate, work, ORDINARY)
        controls = check_resources(history, candidate, work, ORDINARY)
        shutil.rmtree(tools)
        check_matrix(candidate, work, ORDINARY)
        print(json.dumps({"source": ORDINARY, "packaged_executable": digest(binary), "baseline_cases": 10,
                          "scenarios": ["original", "installed", "without-tools"], "controls": controls}))


if __name__ == "__main__":
    main()
