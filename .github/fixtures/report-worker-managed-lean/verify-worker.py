#!/usr/bin/env python3
"""Exercise the protected worker's real inventory with local compiler and report transport."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tarfile
import tempfile

MODULE = "D5.S0.Rewriting.TalmageListReversalRefutation"
SOURCE = MODULE.replace(".", "/") + ".lean"
PROGRESS = ".github/scripts/report_progress.py"
WORKFLOW = ".github/workflows/report-release-publish.yml"
ROOT_INPUTS = (".gitignore", "Makefile", "global.json", "lean-toolchain",
               "lakefile.toml", "lake-manifest.json", "Reg/lakefile.toml", "Reg/lake-manifest.json",
               "Meta/omegamath-release.json", ".config/mise/conf.d/reg-interface.toml",
                ".config/mise/conf.d/reg-workspace.toml", ".config/mise/conf.d/lean-inspector.toml",
               ".config/mise/conf.d/lean-scoped-targets.toml", "lean-report-inputs.json", SOURCE)

PROBE = """
import json
import os
from pathlib import Path
import sys
from types import SimpleNamespace

root = Path.cwd()
progress = Path(sys.argv[1])
sys.path.insert(0, str(progress.parent))
import report_progress as report

module = sys.argv[2]
source = report.checkout(root)
mathlib, version = report.publication_mathlib(root)
_, compiler = report.checkout_targets(root, kind='compiler')
plan = dict(schema=report.SCHEMA, kind='compiler', source=source, version='lean-modules-' + source,
            mathlib=mathlib, mathlib_version=version, targets=compiler)
modules, targets = report.check_inputs(root, source, plan)
keys = report.report_keys(targets)
assert module in keys and modules[module].report_utility['claimModule'] == module
layout = dict(schema=report.SCHEMA_PROGRESS, layout_kind='compiler-owners', source=source, mathlib=mathlib,
              compiler_plan_digest='1'*64, compiler_parent=dict(run=1,attempt=1),
              groups={'owned':{'members':keys}}, lanes=[['owned']])

# Supply the two external transport observations locally. The dispatcher,
# inventory, plan validation and managed subprocess are the working sources.
report.compiler_status = lambda *_: None
remote = SimpleNamespace(version=lambda commit: 'lean-modules-' + commit + '-report',
                         matches_publication_layout=lambda *args: args[-1] == layout)
def transfer(root, layout, plan, groups, parent, remote, compiler_remote, progress, modules, targets):
    assert set(groups) == {'owned'} and parent == (1, 1)
    return dict(key=targets[module]['key'], deps=targets[module]['report_inputs'],
                utility=modules[module].report_utility, compiler=compiler[module],
                inventory_count=len(targets), file=str(modules[module].source))
report.run_owner_lane = transfer
print(json.dumps(report.run_lane(root, layout, plan, ['owned'], 1, 1, remote, None, None), sort_keys=True))
"""

def git(repo, *args):
    return subprocess.check_output(["git", "--git-dir", repo, *args])

def run(cwd, env, *args, check=True):
    return subprocess.run(args, cwd=cwd, env=env, check=check, text=True, capture_output=True, timeout=120)

def materialize(repo, rev, root, paths):
    for path in paths:
        dest = root / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(git(repo, "show", f"{rev}:{path}"))

def bound_package(path, root):
    root.mkdir()
    with tarfile.open(path) as package:
        package.extractall(root, filter="data")
    return root / "trureturing-compiled-judge-runtime"

def record(root, env):
    run(root, env, "git", "init", "-q")
    run(root, env, "git", "add", ".")
    run(root, env, "git", "-c", "user.name=Report worker fixture", "-c",
        "user.email=fixture@invalid", "commit", "-qm", "Select a real utility report")

def prepare_packages(root, env, donor):
    requirements = json.loads((root / "Reg/lake-manifest.json").read_text())["packages"]
    packages = root / ".lake/packages"
    packages.mkdir(parents=True)

    def checkout(package):
        dependency = packages / package["name"]
        run(root, env, "git", "init", "-q", dependency)
        run(dependency, env, "git", "remote", "add", "origin", package["url"])
        if donor:
            storage = run(donor / package["name"], env, "git", "rev-parse",
                          "--path-format=absolute", "--git-common-dir").stdout.strip()
            (dependency / ".git/objects/info/alternates").write_text(f"{storage}/objects\n")
        present = run(dependency, env, "git", "cat-file", "-e", package["rev"] + "^{commit}", check=False)
        if present.returncode:
            run(dependency, env, "git", "config", "remote.origin.promisor", "true")
            run(dependency, env, "git", "config", "remote.origin.partialclonefilter", "blob:none")
            run(dependency, env, "git", "fetch", "--filter=blob:none", "--depth=1", "origin", package["rev"])
        prefix = "/" + package["subDir"] if package.get("subDir") else ""
        patterns = ["/lean-toolchain", "/.gitignore", f"{prefix}/{package['configFile']}",
                    f"{prefix}/{package['manifestFile']}"]
        if package["name"] == "leanInspectorInterface":
            patterns += [f"{prefix}/", "/tools/lean-inspector-interface/"]
        run(dependency, env, "git", "config", "core.sparseCheckout", "true")
        (dependency / ".git/info/sparse-checkout").write_text("\n".join(patterns) + "\n")
        run(dependency, env, "git", "checkout", "--detach", "-q", package["rev"])

    with ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(checkout, (package for package in requirements if package["type"] == "git")))


def main(repo, plan_path, candidate, previous, out, historical_archive, donor):
    plan = json.loads(plan_path.read_text())
    out.mkdir(parents=True, exist_ok=True)
    rev = plan["head"]
    env = os.environ | {"PYTHONDONTWRITEBYTECODE": "1", "DOTNET_CLI_TELEMETRY_OPTOUT": "1"}
    with tempfile.TemporaryDirectory(prefix="report-worker-") as scratch:
        scratch = Path(scratch).resolve()
        runtime = bound_package(candidate, scratch / "runtime")
        rollback = bound_package(previous, scratch / "previous")
        probe = scratch / "worker.py"
        probe.write_text(PROBE)
        observed = {}
        cases = ("managed", "restore", "rollback") + (("historical", "pinned-archive") if historical_archive else ())
        for label in cases:
            checkout = scratch / label
            checkout.mkdir()
            package = rollback if label == "rollback" else runtime
            local_env = env | {"GITHUB_WORKSPACE": str(checkout), "MISE_TRUSTED_CONFIG_PATHS": str(checkout)}
            helpers = [p for p in git(repo, "ls-tree", "-r", "--name-only", rev, ".github/scripts")
                       .decode().splitlines() if p.rsplit("/", 1)[-1].startswith(("report_", "restore_report_"))]
            files = (*ROOT_INPUTS, *helpers)
            if label != "rollback":
                files += ("Meta/report-worker-managed-lean/mise.toml",)
            if label in ("historical", "pinned-archive"):
                files += ("Meta/tools-release.json", ".github/scripts/install-tools.py", ".editorconfig",
                          "Directory.Build.props", "Directory.Packages.props")
            checkout_rev = plan["restored"] if label == "restore" else plan["rollback"] if label == "rollback" else rev
            materialize(repo, checkout_rev, checkout, files)
            # Constrain report selection to the checked-out D5 sources while
            # keeping the project's registered report configuration.
            config = checkout / "lean-report-inputs.json"
            contents = json.loads(config.read_text())
            contents["report_modules"]["include"] = [{"pattern": SOURCE, "optional": False}]
            config.write_text(json.dumps(contents))
            record(checkout, local_env)
            if label == "managed":
                prepare_packages(checkout, local_env, donor)
            elif label != "rollback":
                shutil.copytree(scratch / "managed/.lake/packages", checkout / ".lake/packages")
            command = [package, "--host-root", checkout, "report-worker"]
            if label in ("historical", "pinned-archive"):
                expected = json.loads((checkout / "Meta/tools-release.json").read_text())["sha256"]
                assert hashlib.file_digest(historical_archive.open("rb"), "sha256").hexdigest() == expected
                run(checkout, local_env, "python3", ".github/scripts/install-tools.py", "--archive", historical_archive)
                if label == "historical":
                    build = run(checkout, local_env, "make", "-C", "tools", "dotnet",
                                "DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj", check=False)
                    (out / "historical-build.log").write_text(build.stdout + build.stderr)
                    assert build.returncode == 0, build.stdout + build.stderr
                    assert (checkout / "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll").is_file()
            else:
                prep = run(checkout, local_env, *command, "prepare", check=False)
                (out / (label + "-prepare.log")).write_text(prep.stdout + prep.stderr)
                if label == "rollback":
                    assert prep.returncode != 0
                    assert not (checkout / "Meta/report-worker-managed-lean/mise.toml").exists()
                    observed[label] = {"previous_runtime_exit": prep.returncode, "profile_removed": True}
                    continue
                assert prep.returncode == 0, prep.stderr
                assert Path(prep.stdout.strip()).is_dir(), prep.stdout
                assert not (checkout / "tools/.release-sha256").exists()
                assert not list((checkout / "build/tools-releases").glob("*.tar.gz"))
                assert not (checkout / "Meta/tools-release.json").exists()
                assert not (checkout / "tools/StrataLint.Lean").exists()
            if label == "historical":
                entry = ["python3", "-B", probe, checkout / PROGRESS, MODULE]
            else:
                entry = [*command, "run", probe, checkout / PROGRESS, MODULE]
            result = run(checkout, local_env, *entry, check=False)
            (out / (label + ".log")).write_text(result.stdout + result.stderr)
            assert result.returncode == 0, result.stdout + result.stderr
            policy = json.loads(result.stdout.splitlines()[-1])
            marker = "Report utility input read by StrataLint.Lean at "
            assert (marker in result.stderr) == (label != "historical")
            if label != "historical":
                assert marker + str(package.parent / "managed/StrataLint.Lean.dll") in result.stderr
            observed[label] = policy | {"exit": result.returncode}
        assert observed["managed"] == observed["restore"]
        if historical_archive:
            # The archived issuer retains its original compiler key. Match the
            # managed consumer on that same issuer and compare the utility facts
            # with the independent issuer as well.
            assert observed["historical"] == observed["pinned-archive"]
            assert observed["historical"]["utility"] == observed["managed"]["utility"]
        receipt = dict(head=rev, base=plan["base"], machine=platform.machine(), system=platform.system(),
                       archive=hashlib.file_digest(candidate.open("rb"), "sha256").hexdigest(),
                       cases=observed)
        (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("repo")
    cli.add_argument("plan", type=Path)
    cli.add_argument("candidate", type=Path)
    cli.add_argument("previous", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--historical-archive", type=Path)
    cli.add_argument("--local-packages", type=Path)
    args = cli.parse_args()
    main(str(Path(args.repo).resolve()), args.plan.resolve(), args.candidate.resolve(), args.previous.resolve(),
         args.out.resolve(), args.historical_archive.resolve() if args.historical_archive else None,
         args.local_packages.resolve() if args.local_packages else None)
