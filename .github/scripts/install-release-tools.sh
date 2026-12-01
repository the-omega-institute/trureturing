#!/usr/bin/env bash
# Build tools follow the source. Release transport follows the protected publisher.
set -euo pipefail
publisher=$(cd "$(dirname "$0")/../.." && pwd)
if [[ ${1:-} != --transport-only ]]; then
  python3 .github/scripts/install-tools.py
fi
if cmp -s Meta/tools-release.json "$publisher/Meta/tools-release.json"; then
  exit 0
fi
python3 "$publisher/.github/scripts/install-tools.py" --cache-from "$PWD"
transport=tools/scripts/worktree
cp "$publisher/$transport/lean_module_remote.py" "$publisher/$transport/lean_generation_objects.py" "$transport/"
