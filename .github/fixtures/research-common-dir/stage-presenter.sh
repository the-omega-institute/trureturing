# Select the package from the checkout that owns this caller before entering a target profile.
script_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd -P) || exit 9
owner=$(git -C "$script_dir" rev-parse --show-toplevel 2>/dev/null) || owner=
if [ -z "$owner" ] && [ -n "${2:-}" ]; then
  explicit_common=$(git -C "$2" rev-parse --path-format=absolute --git-common-dir 2>/dev/null) &&
    owner=$(dirname -- "$explicit_common")
fi
if [ -n "$owner" ] && [ -f "$owner/Meta/research-worktree/mise.toml" ]; then
  exec python3 - "$0" "$P" "${2:-}" "$script_dir" "$owner/Meta/research-worktree" <<'PYTHON'
import json
import os
from pathlib import Path
import subprocess
import sys

script, target, explicit, script_dir, profile = sys.argv[1:]
manager = os.environ.get("OP_BASE_MISE") or "mise"
anchor = ["--common-dir", os.path.abspath(explicit)] if explicit else ["--anchor", script_dir]
try:
    version = subprocess.check_output(
        [manager, "--quiet", "config", "get", "--file", str(Path(profile) / "mise.toml"),
         'tools."http:chrono-worktree".version'], text=True, cwd=profile).strip()
    selected = subprocess.run(
        [manager, "--quiet", "-C", profile, "exec", "http:chrono-worktree@" + version,
         "--", "chrono-worktree", "require-common-dir", *anchor, "--path", os.path.abspath(target)],
        capture_output=True, text=True, env={**os.environ, "MISE_ACTIVATE_AGGRESSIVE":"1"}, cwd=profile)
    reply = json.loads(selected.stdout if selected.returncode in (0, 1) else selected.stderr)
    if selected.returncode in (0, 1):
        actual, expected = reply["common_dir"], reply["expected_common_dir"]
        if selected.returncode == 0:
            # Keep the existing host's free-space unit and its empty Linux value.
            df = subprocess.run(["df", "-g", "/System/Volumes/Data"], capture_output=True, text=True)
            last = df.stdout.splitlines()[-1].split() if df.stdout else []
            free = last[3] if len(last) >= 4 else ""
            print(f"BASE_CHECK_OK path={target} common-dir={actual} free-gi={free}")
            sys.exit(0)
        print(f"BASE_CHECK_FOREIGN_CLONE path={target} common-dir={actual} expected={expected}", file=sys.stderr)
        print(f"Open the lane on the base instead: cd {os.path.dirname(expected)} && make worktree KIND=<kind> NAME=<lane>", file=sys.stderr)
        sys.exit(7)
    diagnostic = {"path": f"BASE_CHECK_NO_PATH {target}", "repository": f"BASE_CHECK_NOT_A_REPO {target}",
                  "anchor": f"BASE_CHECK_NO_EXPECTED {explicit}" if explicit else
                            f"BASE_CHECK_NO_DEFAULT script is not inside a git checkout: {script}"}
    print(diagnostic[reply["reason"]], file=sys.stderr)
except (OSError, subprocess.CalledProcessError, KeyError, ValueError) as error:
    print(f"BASE_CHECK_PROVIDER_FAILED {error}", file=sys.stderr)
sys.exit(9)
PYTHON
fi

