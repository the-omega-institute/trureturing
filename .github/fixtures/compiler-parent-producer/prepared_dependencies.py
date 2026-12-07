"""Prepare pinned sparse Lake dependencies for the ARM replay."""
from pathlib import Path
import subprocess

MODULE = "D5Checks.CompareLocalDecls"

def record(root, message):
    run(root, "git", "add", ".")
    run(root, "git", "-c", "user.name=Compiler CI", "-c", "user.email=compiler-ci@invalid",
        "commit", "-qm", message)


def run(root, *args, **kwargs):
    return subprocess.run(args, cwd=root, check=True, text=True, **kwargs)


def prepare_dependency(root, package, local_packages):
    dependency = root / ".lake/packages" / package["name"]
    dependency.mkdir()
    run(dependency, "git", "init", "-q")
    run(dependency, "git", "config", "remote.origin.url", package["url"])
    revision = package["rev"]
    if local_packages:
        checkout = local_packages / package["name"]
        git_dir = run(checkout, "git", "rev-parse", "--path-format=absolute", "--git-common-dir",
                      stdout=subprocess.PIPE).stdout.strip()
        (dependency / ".git/objects/info/alternates").write_text(f"{git_dir}/objects\n")
    else:
        run(dependency, "git", "config", "remote.origin.promisor", "true")
        run(dependency, "git", "config", "remote.origin.partialclonefilter", "blob:none")
        run(dependency, "git", "fetch", "--depth=1", "--filter=blob:none", "--no-tags", "-q", "origin", revision)
    subdir = package.get("subDir")
    prefix = f"/{subdir}" if subdir else ""
    paths = ["/lean-toolchain", "/.gitignore", f"{prefix}/{package['configFile']}",
             f"{prefix}/{package['manifestFile']}"]
    if package["name"] == "leanInspectorInterface":
        paths += ["/tools/lean-inspector-interface/"]
    if package["name"] == "mathlib":
        paths += ["/scripts/", "/widget/package.json", "/widget/package-lock.json"]
    run(dependency, "git", "config", "core.sparseCheckout", "true")
    (dependency / ".git/info/sparse-checkout").write_text("\n".join(paths) + "\n")
    run(dependency, "git", "checkout", "--detach", "-q", revision)
