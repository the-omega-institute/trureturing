from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

fixture, host, output, native = [Path(arg).resolve() for arg in sys.argv[1:]]
output.mkdir(exist_ok=True)
business = json.loads((fixture / "business.json").read_bytes())
owned_release = json.loads((fixture / "release.json").read_bytes())
candidate = json.loads((fixture / "host-candidate.json").read_bytes())
entry = host / ".github/scripts/scribe-content-checks.sh"
profile = host / "Meta/scribe-content-checks"
legacy = host / "tools/scripts/workflow/scribe-content-checks.sh"
environment = dict(os.environ, MISE_TRUSTED_CONFIG_PATHS=str(host),
                   MISE_CEILING_PATHS=str(host.parent), MSBUILDDISABLENODEREUSE="1",
                   DOTNET_CLI_USE_MSBUILD_SERVER="0", SCRIBE_DOTNET=shutil.which("dotnet"),
                   SCRIBE_FIXTURE_EXIT="29", STRATALINT_LEAN_REPORT="inherited")
if sys.platform == "darwin":
    environment["PATH"] = "/opt/homebrew/bin:" + environment["PATH"]

def run(args, cwd=host, env=environment, **opts):
    return subprocess.run(args, cwd=cwd, env=env, **opts)

def git(*args):
    return run(["git", *args], check=True, capture_output=True, text=True).stdout.strip()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

assert sha(legacy) == (fixture / "legacy.sha256").read_text().strip()
legacy_text = legacy.read_bytes()
report = fixture / "local-scoped-lean-report.json"
assert sha(report) == business["report_sha256"]
assert sha(Path(str(report) + ".materials.zip")) == business["materials_sha256"]
probe_source = output / "selected"
probe_source.mkdir(exist_ok=True)
for name in ("Program.cs", "Selected.csproj"):
    shutil.copy2(fixture / name, probe_source / name)
run(["dotnet", "build", "-c", "Release", "Selected.csproj"], cwd=probe_source, check=True)
probe = probe_source / "bin/Release/net10.0/Selected.dll"
assert native.is_file() and probe.is_file()
empty = output / "empty file"
empty.write_bytes(b"")
docs = output / "changed paths"
docs.write_bytes(b"".join(x.encode() + b"\0" for x in business["paths"]))
targets = output / "target modules"
targets.write_bytes((business["module"].replace(".", "/") + ".lean").encode() + b"\0")
absent = output / "missing file"
nested = host / "Blueprint"
bad = output / "invalid report.json"
bad.write_text("{}\n")
def relative(file, root):
    return os.path.relpath(file, root)
cases = [
    ("wrong-count", [], output, 2, "usage: scribe-content-checks.sh"),
    ("missing-dll", ["", absent, empty, empty], output, 2, "candidate DLL missing"),
    ("missing-report", [absent, native, empty, empty], output, 2, "report missing or empty"),
    ("empty-report", [empty, native, empty, empty], output, 2, "report missing or empty"),
    ("missing-paths", ["", native, absent, empty], output, 2, "PATHS_FILE must"),
    ("missing-targets", ["", native, empty, absent], nested, 2, "TARGETS_FILE must"),
    ("directory", ["", native, output, empty], output, 2, "PATHS_FILE must"),
    ("empty-real", ["", native, empty, empty], output, 0, ""),
    ("report-with-empty-targets", [report, native, empty, empty], output, 2, "omit --report"),
    ("malformed", [bad, native, docs, targets], host, 2, ""),
    ("real-target", [report, native, empty, targets], host, 0, ""),
    ("real-blueprint", [report, native, docs, targets], host, 0, ""),
    ("real-markdown-no-report", ["", native, docs, empty], output, 2, ""),
    ("selected-manifests", ["", probe, relative(docs, host), relative(targets, host)], nested, 29, ""),
    ("selected-dll", ["", relative(probe, host), docs, targets], host, 29, ""),
    ("selected-report", [report, probe, docs, targets], output, 29, ""),
    ("selected-relative-report", [relative(report, output), probe, docs, targets], output, 29, ""),
]
rows = []
graph = []
cold = Path(tempfile.mkdtemp(prefix="mise-cold-", dir=output))
wrapper_env = dict(environment, MISE_DATA_DIR=str(cold / "data"), MISE_CACHE_DIR=str(cold / "cache"))
def observe(mode, command, reference=None, bare=False):
    results = {}
    for label, args, cwd, code, diagnostic in cases:
        key = mode + "-" + label
        env = wrapper_env if command == entry else environment
        child = run([command, *map(str, args)], cwd=cwd, env=env, capture_output=True)
        for suffix, stream in (("stdout", child.stdout), ("stderr", child.stderr)):
            (output / (key + "." + suffix)).write_bytes(stream)
        if bare and label in ("real-target", "real-blueprint"):
            code, diagnostic = 2, "required dependency_sources registration has no files"
        assert (child.returncode, diagnostic.encode() in child.stderr) == (code, True), (key, child.returncode, child.stderr[-1500:])
        found = (child.returncode, child.stdout, child.stderr)
        if reference is not None:
            assert found == reference[label], (key, found, reference[label])
        if label.startswith("selected-"):
            actual = json.loads(child.stdout)
            expected_args = ["content-check", "--scoped"]
            if args[0]:
                expected_args.extend(["--report", str(args[0])])
            expected_args.extend(["--targets-from", str(args[3]), "--paths-from", str(args[2])])
            assert (actual["cwd"], actual["report"], actual["args"]) == (str(host), str(args[0]), expected_args), actual
        results[label] = found
        rows.append(dict(mode=mode, case=label, exit=child.returncode))
        print(key, child.returncode, flush=True)
    return results

initial = git("rev-parse", "HEAD")
assert initial == candidate["head"] and not git("status", "--porcelain")
try:
    git("checkout", "--detach", candidate["base"])
    before = observe("historical", legacy)
    git("checkout", "--detach", initial)
    observe("candidate", entry, before)
    installed = run(["mise", "-q", "-C", profile, "which", "scribe-content-checks"], env=wrapper_env,
                    capture_output=True, check=True, text=True)
    exe = Path(installed.stdout.strip()).resolve()
    assert exe.is_relative_to(cold.resolve()) and os.access(exe, os.X_OK) and sha(exe) == owned_release["digest"], exe
    files = output / "filemap-scope.json"
    files.write_text(json.dumps(dict(paths=sorted(candidate["files"]), actors=False)))
    for args in (["make", "filemap"], ["make", "filemap-conform", "FILEMAP_SCOPE=" + str(files)]):
        child = run(args, capture_output=True)
        for suffix, stream in (("stdout", child.stdout), ("stderr", child.stderr)):
            (output / (args[1] + "." + suffix)).write_bytes(stream)
        assert child.returncode == 0, (args, child.stdout[-1000:], child.stderr[-1500:])
    for file in (entry, profile / "mise.toml"):
        name = str(file.relative_to(host))
        assert name in (host / "Generated/FILEMAP.md").read_text()
        changed = output / "projection.list"
        changed.write_bytes(name.encode() + b"\0")
        data = file.read_bytes()
        try:
            file.write_bytes(data + b"\n")
            args = ["mise", "-q", "-C", host / "Meta/local-gate", "exec", "http:trureturing-scribe-lean-inputs", "--",
                    "/usr/bin/env", "-C", host, "trureturing-scribe", "lean-inputs", "--affected", "--paths-from", changed, "--base", "HEAD"]
            child = run(args, capture_output=True)
            (output / (file.name + ".scope.stdout")).write_bytes(child.stdout)
            (output / (file.name + ".scope.stderr")).write_bytes(child.stderr)
            assert child.returncode == 0, child.stderr[-1500:]
            chosen = json.loads(child.stdout)["targets"]
            assert len(chosen) == 18 and "D5.S0.Conventions.TotalCode" in chosen, chosen
            graph.append(dict(path=name, targets=chosen))
        finally:
            file.write_bytes(data)
    moved = []
    try:
        for f in (host / "Meta/tools-release.json", host / "tools", host / "build/tools-releases"):
            saved = output / ("previous-" + f.name)
            assert not saved.exists()
            f.rename(saved)
            moved.append((f, saved))
        legacy.parent.mkdir(parents=True)
        legacy.write_bytes(legacy_text)
        legacy.chmod(0o755)
        try:
            bare = observe("bare-reference", legacy, bare=True)
        finally:
            legacy.unlink()
            for name in (legacy.parent, legacy.parent.parent, host / "tools"):
                name.rmdir()
        observe("bare-candidate", entry, bare, bare=True)
    finally:
        for f, saved in reversed(moved):
            saved.rename(f)
    git("restore", "--source=" + candidate["base"], "--staged", "--worktree", "--", *candidate["files"])
    git("commit", "-m", "Exercise rollback of just the four-argument Scribe entry")
    assert git("rev-parse", "HEAD^{tree}") == git("rev-parse", candidate["base"] + "^{tree}")
    observe("rollback", legacy, before)
finally:
    git("checkout", "--detach", initial)
assert not git("status", "--porcelain")
(output / "verified.json").write_text(json.dumps(dict(
    runs=rows, projections=graph, asset=owned_release["digest"], report=sha(report),
    materials=business["materials_sha256"], files=sorted(candidate["files"])), indent=2) + "\n")
