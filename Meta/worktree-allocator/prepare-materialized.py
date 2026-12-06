"""Resolve the selected Inspector providers and call them for an exact registered worktree."""
import json
import os
from pathlib import Path
import subprocess
import sys

PROFILE = Path(__file__).resolve().parent / "materialized/owner"
HOST = Path(__file__).resolve().parents[2]
RUNTIME = "http:trureturing-compiled-judge-runtime"
WORKSPACE = "http:trureturing-reg-workspace"


def tool(directory, name, command=None, environment=None):
    flags = ["mise", "-C", directory]
    subprocess.run([*flags, "install", name], check=True, stdout=sys.stderr, env=environment)
    selector = ["which", command, "--tool", name] if command else ["where", name]
    return Path(subprocess.check_output([*flags, *selector], text=True, env=environment).strip())


def validate_reg(target):
    names = {"root_manifest": "lake-manifest.json", "reg_manifest": "Reg/lake-manifest.json",
             "reg_lakefile": "Reg/lakefile.toml"}
    snapshot = {key:(target / value).read_text() for key, value in names.items()}
    verifier = os.environ.get("TRURETURING_REG_MANIFEST")
    if not verifier:
        folder = target / ".config/mise/conf.d"
        context = dict(os.environ, MISE_OVERRIDE_CONFIG_FILENAMES="reg-interface.toml", MISE_CEILING_PATHS=str(folder.parent))
        verifier = tool(folder, "http:trureturing-interface-inventory", "trureturing-reg-manifest", context)
    subprocess.run([verifier], input=json.dumps(snapshot).encode(), check=True, stdout=sys.stderr)


def main():
    phase, _, path, _, _ = sys.argv[1:]
    target = Path(path)
    if phase == "check" and (not (target / "tools").is_dir() or (target / "tools").is_symlink()
                              or not (target / ".config/mise/conf.d/reg-interface.toml").is_file()):
        return 78
    runtime = tool(HOST / "Meta/local-gate", RUNTIME)
    worker = tool(PROFILE, WORKSPACE, "trureturing-reg-workspace")
    if phase == "check":
        try:
            validate_reg(target)
            for operation in ["check-materialized-pins", "admit-materialized"]:
                subprocess.run([worker, operation, target, runtime], check=True, stdout=sys.stderr)
        except (OSError, subprocess.CalledProcessError, ValueError):
            return 78
    elif phase == "prepare":
        subprocess.run([worker, "restore-materialized", target, runtime], check=True, stdout=sys.stderr)
        subprocess.run([worker, "prepare", target], check=True, stdout=sys.stderr)
        subprocess.run([worker, "check", target], check=True, stdout=sys.stderr)
        subprocess.run([worker, "check-materialized", target, runtime], check=True, stdout=sys.stderr)
    else:
        raise ValueError("unknown worktree preparation phase")
    print("{}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
