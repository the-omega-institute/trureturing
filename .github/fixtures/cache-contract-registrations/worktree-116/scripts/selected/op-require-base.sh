#!/bin/bash
# op-require-base.sh <path> [expected-git-common-dir]
#
# Refuse a worktree that does not hang off the canonical base checkout.
#
# Automatic cache seeding looks for a donor only inside the same clone: a linked worktree clones
# the .lake of its clone's main checkout. Unless STRATALINT_LEAN_CACHE_DONOR_REPOSITORY names an
# explicit donor, an extra `git clone` therefore provisions a separate .lake (Release restore or
# rebuild) that shares no blocks with the base, and a full report run on one costs the volume a
# fresh copy. Dispatching a seat to a worktree of a second clone spends that cost silently: the
# lane builds, the gates pass, and the only symptom is the volume filling up somewhere no one is
# looking.
#
# Occupancy is judged by `df` and by before/after deltas around a deletion. `du` cannot be used:
# it counts clonefile and hard-linked blocks once per path, so summing the top-level directories
# on this host reported 1842 GiB against a volume using 791 GiB.
#
# Without an explicit argument the base is the clone that holds this script.
set -u

P="${1:?worktree path}"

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


common_dir() {
  local dir
  dir=$(git -C "$1" rev-parse --path-format=absolute --git-common-dir 2>/dev/null) || return 1
  (CDPATH= cd -- "$dir" && pwd -P)
}

if [ -n "${2:-}" ]; then
  EXPECTED=$(CDPATH= cd -- "$2" 2>/dev/null && pwd -P) || { echo "BASE_CHECK_NO_EXPECTED $2" >&2; exit 9; }
else
  EXPECTED=$(common_dir "$(dirname "$0")") || {
    echo "BASE_CHECK_NO_DEFAULT script is not inside a git checkout: $0" >&2; exit 9; }
fi

[ -d "$P" ] || { echo "BASE_CHECK_NO_PATH $P" >&2; exit 9; }

COMMON=$(common_dir "$P") || { echo "BASE_CHECK_NOT_A_REPO $P" >&2; exit 9; }

if [ "$COMMON" != "$EXPECTED" ]; then
  echo "BASE_CHECK_FOREIGN_CLONE path=$P common-dir=$COMMON expected=$EXPECTED" >&2
  echo "Open the lane on the base instead: cd $(dirname "$EXPECTED") && make worktree KIND=<kind> NAME=<lane>" >&2
  exit 7
fi

echo "BASE_CHECK_OK path=$P common-dir=$COMMON free-gi=$(df -g /System/Volumes/Data 2>/dev/null | tail -1 | awk '{print $4}')"
