import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

WORKFLOW = ".github/workflows/ci-lean-release-compile.yml"
ACTION = ".github/actions/lean-compile-layer/action.yml"
PREPARER = ".github/actions/lean-cache-release-seed/prepare-compiler.sh"
PIN = "Meta/tools-release.json"
DRIVER = "tools/scripts/worktree/lean_compile_layers.py"
PROFILE = "Meta/cold-compiler-support/mise.toml"
CONTROLLER = "build/reg-interface-workflow"
REPO = "the-omega-institute/trureturing"
FILES = (ACTION, PREPARER, PIN, ".github/scripts/install-tools.py",
         ".config/mise/conf.d/reg-interface.toml", ".config/mise/conf.d/reg-workspace.toml",
         "Reg/lake-manifest.json", "Reg/lakefile.toml", "lean-toolchain",
         "lakefile.toml", "lake-manifest.json", "Makefile", ".gitignore")
BASH = ("bash", "--noprofile", "--norc", "-e", "-o", "pipefail", "-c")


def git(repository, *args):
    return subprocess.check_output(["git", "-C", repository, *args])


def read(repository, revision, path):
    return git(repository, "show", f"{revision}:{path}")


def block(text, step):
    segment = text.split(f"      - id: {step}\n", 1)[1]
    next_step = re.split(r"\n      - |\n  worker:", segment, maxsplit=1)[0]
    body = next_step.split("        run: |\n", maxsplit=1)[1]
    return "\n".join(line[10:] for line in body.splitlines()) + "\n"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("objects", type=Path)
    parser.add_argument("base")
    parser.add_argument("candidate")
    parser.add_argument("source")
    parser.add_argument("consumer")
    parser.add_argument("aggregate", type=Path)
    parser.add_argument("original", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--rollback-profile", type=Path)
    parser.add_argument("--smoke", action="store_true")
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    original = block(read(args.objects, args.base, WORKFLOW).decode(), "support")
    if args.base == json.loads(args.original.read_text())["revision"]:
        assert digest(original.encode()) == json.loads(args.original.read_text())["body_sha256"]
    candidate = block(read(args.objects, args.candidate, WORKFLOW).decode(), "support")
    old_route = block(read(args.objects, args.base, WORKFLOW).decode(), "route")
    new_route = block(read(args.objects, args.candidate, WORKFLOW).decode(), "route")
    assert old_route == new_route
    report = {}
    with tempfile.TemporaryDirectory(prefix="cold-support-", dir=out) as temp:
        scratch = Path(temp)
        root = scratch / "selected source"
        subprocess.run(["git", "init", "-q", root], check=True)
        common = git(args.objects, "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
        (root / ".git/objects/info/alternates").write_text(common + "\n")
        git(root, "update-ref", "--no-deref", "HEAD", args.source)
        files = {}
        for path in FILES:
            if git(args.objects, "ls-tree", args.source, "--", path):
                files[path] = read(args.objects, args.source, path)
                file = root / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(files[path])

        pin = json.loads(files[PIN])
        archive = root / f"build/tools-releases/{pin['sha256']}.tar.gz"
        archive.parent.mkdir(parents=True)
        assert digest(args.aggregate.read_bytes()) == pin["sha256"]
        shutil.copyfile(args.aggregate, archive)
        profile = root / CONTROLLER / PROFILE
        profile.parent.mkdir(parents=True)
        release_profile = read(args.objects, args.candidate, PROFILE)
        profile.write_bytes(release_profile)
        config = root / CONTROLLER / ".config/mise/conf.d"
        config.mkdir(parents=True)
        for name in ("reg-interface.toml", "reg-workspace.toml"):
            path = f".config/mise/conf.d/{name}"
            if git(args.objects, "ls-tree", args.candidate, "--", path):
                (config / name).write_bytes(read(args.objects, args.candidate, path))
        env = os.environ | {
            "PATH": str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"],
            "GITHUB_WORKSPACE": str(root), "GITHUB_REPOSITORY": REPO,
            "GITHUB_WORKFLOW_SHA": args.candidate, "TRURETURING_REG_CONFIG_DIR": str(config),
            "MISE_TRUSTED_CONFIG_PATHS": str(root), "MISE_YES": "1", "MISE_AUTO_INSTALL": "0",
            "MISE_CEILING_PATHS": str(root / CONTROLLER / "Meta"),
            "MISE_ACTIVATE_AGGRESSIVE": "1", "MISE_GITHUB_ATTESTATIONS": "0",
            "MISE_DATA_DIR": str(out / "mise-data"), "MISE_CACHE_DIR": str(out / "mise-cache"),
            "MISE_STATE_DIR": str(out / "mise-state"), "MISE_CONFIG_DIR": str(out / "mise-config"),
            "PYTHONDONTWRITEBYTECODE": "1",
        }

        def bindings():
            subprocess.run(["mise", "-C", profile.parent, "install", "http:trureturing-compiler-cache"],
                           cwd=root, env=env, check=True)

        def execute(label, body, sha, extras=None, child_env=None):
            target = scratch / (label + ".actions")
            target.write_text("existing=1\n")
            context = env if child_env is None else child_env
            result = subprocess.run([*BASH, body], cwd=root, text=True, capture_output=True, timeout=180,
                                    env=context | {"SPARSE_CONSUMER": sha, "GITHUB_SHA": sha,
                                                   "GITHUB_OUTPUT": str(target)} | (extras or {}))
            row = {"exit": result.returncode, "output": target.read_text(),
                   "stdout": result.stdout, "stderr": result.stderr}
            (out / (label + ".json")).write_text(json.dumps(row, indent=2) + "\n")
            return row

        def pair(label, sha, code, flags, child_env=None):
            for variant, body in (("old", original), ("new", candidate)):
                row = execute(label + "-" + variant, body, sha, child_env=child_env)
                assert (row["exit"], row["output"]) == (code, "existing=1\n" + flags), (label, variant, row)
                report.setdefault(label, {})[variant] = {"exit": code, "output": row["output"]}

        bindings()
        both = "supported=true\nsparse=true\n"
        support_only = "supported=true\n"
        matching_case = ("same-source-and-workflow" if args.source == args.candidate
                         else "same-source-distinct-workflow")
        pair(matching_case, args.source, 0, both)
        pair("distinct-consumer-real-pin", args.consumer, 0, support_only)
        if args.smoke:
            (out / "comparison.json").write_text(json.dumps({
                "source": args.source, "old_workflow": args.base, "workflow": args.candidate,
                "different_consumer": args.consumer, "cases": report,
            }, indent=2) + "\n")
            return
        proxy = scratch / "transport"
        proxy.mkdir()
        gh = proxy / "gh"
        gh.write_text("""#!/bin/bash
set -eu
test "$*" = "api -H Accept: application/vnd.github.raw+json repos/$GITHUB_REPOSITORY/contents/Meta/tools-release.json?ref=$GITHUB_SHA --jq .sha256"
printf '%s\\n' "$FIXTURE_RESPONSE"
exit "$FIXTURE_EXIT"
""")
        gh.chmod(0o755)
        wrapped = env | {"PATH": str(proxy) + os.pathsep + env["PATH"]}
        same_pin_env = wrapped | {"FIXTURE_RESPONSE": pin["sha256"], "FIXTURE_EXIT": "0"}
        pair("distinct-consumer-same-digest", args.consumer, 0, both, same_pin_env)
        pair("malformed-consumer-pin", args.consumer, 1, support_only,
             wrapped | {"FIXTURE_RESPONSE": "null", "FIXTURE_EXIT": "0"})
        pair("missing-consumer-pin", args.consumer, 1, support_only,
             wrapped | {"FIXTURE_RESPONSE": "", "FIXTURE_EXIT": "1"})
        (root / PREPARER).unlink()
        pair("no-sparse-preparer", args.consumer, 0, support_only)
        (root / PREPARER).write_bytes(files[PREPARER])
        (root / PIN).unlink()
        pair("absent-aggregate-pin", args.source, 1, "")
        (root / PIN).write_text("{")
        pair("corrupt-aggregate-pin", args.source, 1, "")
        (root / PIN).write_bytes(files[PIN])
        for name, body in (("old", original), ("new", candidate)):
            driver = root / DRIVER
            driver.write_text("raise SystemExit(97)\n")
            row = execute("poisoned-installed-script-" + name, body, args.source)
            assert row["exit"] == 0 and row["output"] == "existing=1\n" + both, row
            assert b"raise SystemExit(97)\n" != driver.read_bytes()
            report.setdefault("poisoned-installed-script", {})[name] = {"exit": 0, "repaired": True}
        (root / ACTION).unlink()
        pair("historical-no-action", args.source, 0, "")
        (root / ACTION).write_bytes(files[ACTION])
        if args.rollback_profile:
            profile.write_bytes(args.rollback_profile.read_bytes())
            bindings()
            row = execute("single-profile-rollback", candidate, args.source)
            assert row["exit"] != 0 and row["output"] == "existing=1\n", row
            report["single-profile-rollback"] = row
            profile.write_bytes(release_profile)
            bindings()
            pair("restored-profile", args.source, 0, both)

        route_cases = [
            ("native", "key", "false", "false", "auto", "legacy"),
            ("indexed", "", "true", "false", "auto", "auto"),
            ("previous", "", "false", "true", "release", "release"),
            ("sparse", "", "false", "true", "auto", "release"),
            ("miss", "", "false", "false", "auto", "parallel"),
            ("parallel", "", "false", "false", "parallel", "parallel"),
            ("required-release-miss", "", "false", "false", "release", ""),
        ]
        for label, native, indexed, previous, strategy, seed in route_cases:
            row = execute("route-" + label, new_route, args.source,
                          dict(NATIVE=native, INDEXED=indexed, PREVIOUS=previous, STRATEGY=strategy))
            flags = f"seed={seed}\n" if seed else ""
            assert (row["exit"], row["output"]) == (0 if seed else 1, "existing=1\n" + flags), row
            report["route-" + label] = {"exit": row["exit"], "output": row["output"]}
    (out / "comparison.json").write_text(json.dumps({
        "source": args.source, "workflow": args.candidate, "old_workflow": args.base,
        "different_consumer": args.consumer, "original_body_sha256": digest(original.encode()),
        "cases": report,
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
