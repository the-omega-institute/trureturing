"""Run the composite producer's exact-tag Make restore and check its GitHub handoff."""
import argparse
from contextlib import chdir
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
BASELINE = json.loads((HERE / "baseline.json").read_bytes())
PROFILE = ".config/mise/conf.d/trureturing-compiler-cache.toml"
ACTION = ".github/actions/lean-cache-produce/action.yml"
COMMAND = 'run: make lean-cache-from-github-without-mathlib LEAN_CACHE_MODE=candidate LEAN_CACHE_TAG="$RELEASE_TAG" LEAN_CACHE_SOURCE_COMMIT="$RELEASE_PRODUCER"'
MARKER = ".lake/build/lib/lean/D5/A.olean"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(root, *arguments, **options):
    return subprocess.check_output(["git", "-C", root, *arguments], **options)


def checkout(parent, name, revision, objects):
    tree = parent / name
    subprocess.run(["git", "init", "--quiet", tree], check=True)
    (tree / ".git/objects/info/alternates").write_text(str(objects) + "\n")
    paths = ["/Makefile", "/.config/", "/.gitignore", "/lean-toolchain", "/Meta/",
             "/.github/scripts/install-tools.py", "/" + ACTION]
    git(tree, "sparse-checkout", "init", "--no-cone")
    git(tree, "sparse-checkout", "set", "--no-cone", "--stdin", input="\n".join(paths).encode())
    git(tree, "checkout", "--quiet", "--detach", revision)
    assert git(tree, "rev-parse", "HEAD").decode().strip() == revision
    assert not git(tree, "status", "--porcelain")
    assert COMMAND in (tree / ACTION).read_text()
    return tree


def exercise(host, suite, tag, out, label, settings, expected, *, fault=None):
    target = suite.root
    artifact = target / MARKER
    producer = suite.verification_commit
    shutil.rmtree(target / ".lake/build", ignore_errors=True)
    if fault:
        artifact.parent.mkdir(parents=True)
        artifact.write_bytes(b"retained compiler output\n")
    env_file = out / (label + ".env")
    output_file = out / (label + ".outputs")
    traffic = out / (label + ".transport.jsonl")
    for file in (env_file, output_file, traffic):
        file.unlink(missing_ok=True)
    changes = {"GITHUB_ENV": str(env_file), "GITHUB_OUTPUT": str(output_file), "FAKE_GH_LOG": str(traffic)}
    if fault == "wrong-producer":
        producer = "0" * 40
    elif fault == "unvalidated-source":
        changes["STRATALINT_CACHE_SOURCE_VALIDATED"] = "false"
        changes["STRATALINT_CACHE_CHECKED_OUT_SHA"] = "0" * 40
    elif fault == "pr-prepare":
        changes.update(STRATALINT_CACHE_SOURCE_VALIDATED="false", GITHUB_REF_PROTECTED="true",
                       STRATALINT_CACHE_PR_SOURCE_VALIDATED="true", STRATALINT_CACHE_SOURCE_REF="refs/pull/1/merge",
                       STRATALINT_CACHE_TARGET_REF="refs/heads/dev")
    elif fault == "download":
        changes["FAKE_FAIL_ASSET"] = "1"
    argv = [shutil.which("make"), "-C", str(host), "lean-cache-from-github-without-mathlib",
            "LEAN_CACHE_REPOSITORY=" + str(target), "LEAN_CACHE_MODE=candidate",
            "LEAN_CACHE_TAG=" + tag, "LEAN_CACHE_SOURCE_COMMIT=" + producer]
    archive = suite.remote / tag / "lean-build.tgz"
    previous = archive.read_bytes() if fault == "damaged" else None
    try:
        if previous is not None:
            archive.write_bytes(bytes([previous[0]^1])+previous[1:])
        result = subprocess.run(argv, env=settings | changes, capture_output=True)
    finally:
        if previous is not None:
            archive.write_bytes(previous)
    for stream in ("stdout","stderr"):
        (out / (label + "." + stream)).write_bytes(getattr(result, stream))
    requests = [json.loads(line) for line in traffic.read_text().splitlines()] if traffic.exists() else []
    downloads = [req[req.index("--pattern") + 1] for req in requests if req[:2] == ["release", "download"]]
    observe = lambda file: file.read_text() if file.is_file() else ""
    row = dict(exit=result.returncode, downloads=downloads, outputs=observe(output_file), environment=observe(env_file),
               artifact=sha(artifact.read_bytes()) if artifact.is_file() else None,
               stdout=sha(result.stdout), stderr=sha(result.stderr))
    if expected == "success":
        receipts = [json.loads(line.split(b" ",1)[1]) for line in result.stdout.splitlines() if line.startswith(b"LEAN_CACHE_FETCH ")]
        assert result.returncode == 0 and row["artifact"] == BASELINE["observations"]["historical"]["artifact"], row
        assert any(rec.get("status")=="unpacked" and rec.get("producer_commit_sha")==producer and rec.get("resolved")==tag for rec in receipts)
        assert sorted(downloads) == ["lean-build.tgz", "manifest.json"] and row["outputs"] == "restored=true\n" and row["environment"] == "STRATALINT_RELEASE_CACHE_SEEDED=1\n", row
    else:
        assert result.returncode == 2 and not row["outputs"] and not row["environment"], row
        if expected == "withdrawn":
            assert b"Error 127" in result.stderr and b"lean-cache-publish.sh: No such file" in result.stderr and not downloads and row["artifact"] is None, row
        else:
            assert row["artifact"] == sha(b"retained compiler output\n"), row
            if fault == "download":
                assert downloads == ["manifest.json","lean-build.tgz"], row
            elif fault=="damaged":
                assert any(word in result.stdout.lower() for word in (b"digest", b"sha256", b"checksum")), row
            else:
                assert "lean-build.tgz" not in downloads, row
    return row


def main():
    parser = argparse.ArgumentParser()
    for name in ("git","tools","contracts","output"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--host-commit")
    parser.add_argument("--candidate-profile", type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    binding = BASELINE["binding"]
    for file, digest in [(args.tools, BASELINE["historical_tools"]["sha256"]), (args.contracts, BASELINE["fixture_release_sha256"])]:
        assert sha(file.read_bytes()) == digest
    objects = Path(git(args.git, "rev-parse","--path-format=absolute","--git-path","objects").decode().strip())
    previous = (HERE / "previous.toml").read_bytes()
    assert sha(previous) == "82d85ac6e4c0db371467871089047f0e109ebf79b1dbb0c03f79ea0d65af54de"
    with tempfile.TemporaryDirectory(dir=out) as name:
        scratch = Path(name)
        historical = checkout(scratch, "original", binding["base"], objects)
        retired = checkout(scratch, "retired", binding["retired"], objects)
        assert not (retired / "tools").exists() and not (retired / "Meta/tools-release.json").exists()
        assert git(retired, "rev-parse", "HEAD^{tree}").decode().strip() == binding["tree"]
        subprocess.run([sys.executable, "-I", "-B", historical / ".github/scripts/install-tools.py",
                        "--archive", args.tools.resolve()], cwd=historical, check=True)
        with tarfile.open(args.contracts) as archive:
            archive.extractall(scratch / "contracts", filter="data")
        sys.path.insert(0, str(scratch / "contracts/lib"))
        active = checkout(scratch,"candidate",args.host_commit,objects) if args.host_commit else None
        with chdir(historical):
            from lean_seed_contract import TransportTests
            suite = TransportTests("test_candidate_restores_existing_production_cache_without_aggregate_members")
            try:
                suite.setUp()
                suite.verification_fixture()
                publication = suite.transport("publish")
                assert publication.returncode==0, publication
                snapshot,=suite.remote.iterdir()
                tag=snapshot.name
                assert tag.startswith("lean-cache-v2-"),tag
                settings = suite.transport_environment(**(suite.verification_environment | suite.candidate_consumer()))
                for key in ("LEAN_COMPILER_CACHE","TRURETURING_COMPILER_CACHE_COMPONENT","MAKEFLAGS","MFLAGS"):
                    settings.pop(key, None)
                settings.update({k:v for k,v in os.environ.items() if k.startswith("MISE_")})
                settings.update(MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join(str(tree) for tree in (historical,retired,active) if tree),
                                MISE_CEILING_PATHS=str(scratch), MISE_ACTIVATE_AGGRESSIVE="1", MISE_LOG_LEVEL="error")
                rows = {}
                def run(host,label,expected,fault=None):
                    rows[label] = exercise(host,suite,tag,out,label,settings,expected,fault=fault)
                def verify(host,label):
                    run(host,label,"success")
                    for fault in ("wrong-producer","unvalidated-source","pr-prepare","damaged","download"):
                        run(host,label+"-"+fault,"refused",fault)
                verify(historical,"historical")
                orig = (retired / PROFILE).read_bytes()
                try:
                    (retired / PROFILE).write_bytes(previous)
                    run(retired,"alpha36","withdrawn")
                    if args.candidate_profile:
                        selected = args.candidate_profile.read_bytes()
                        old = tomllib.loads(previous.decode())
                        new = tomllib.loads(selected.decode())
                        tool = "http:trureturing-compiler-cache"
                        assert new["tools"].pop(tool) != old["tools"].pop(tool) and new == old
                        if active:
                            assert (active / PROFILE).read_bytes()==selected
                            verify(active,"candidate-head")
                            if not (active/"Meta/tools-release.json").exists():
                                assert not (active/"tools").exists()
                                try:
                                    (active / PROFILE).write_bytes(previous)
                                    run(active,"retirement-withdrawn","withdrawn")
                                finally:
                                    (active / PROFILE).write_bytes(selected)
                                run(active,"retirement-restored","success")
                                assert not git(active,"status","--porcelain") and not (active/"tools").exists()
                        (retired / PROFILE).write_bytes(selected)
                        verify(retired,"selected")
                        (retired / PROFILE).write_bytes(previous)
                        run(retired,"withdrawn","withdrawn")
                        (retired / PROFILE).write_bytes(selected)
                        verify(retired,"restored")
                finally:
                    (retired / PROFILE).write_bytes(orig)
                assert not git(retired,"status","--porcelain")
                proof = dict(binding=binding, action=ACTION, command=COMMAND, host=args.host_commit,
                             platform=platform.platform(), tag=tag, source=suite.verification_commit, results=rows)
                (out/"accepted.json").write_text(json.dumps(proof,indent=2)+"\n")
            finally:
                suite.tearDown()
                suite.doCleanups()


if __name__ == "__main__":
    main()
