#!/usr/bin/env bash
# Build tools follow the source. Release transport follows the protected publisher.
set -euo pipefail
publisher=$(cd "$(dirname "$0")/../.." && pwd)
if [[ ${1:-} != --transport-only ]]; then
  python3 .github/scripts/install-tools.py
fi
transport=tools/scripts/worktree
if ! cmp -s Meta/tools-release.json "$publisher/Meta/tools-release.json"; then
  python3 "$publisher/.github/scripts/install-tools.py" --cache-from "$PWD"
  cp "$publisher/$transport/lean_module_remote.py" "$publisher/$transport/lean_generation_objects.py" "$transport/"
fi

# Several producer releases share this exact transport. A newer transport
# supplies its own implementation and dependencies.
if [[ ${GITHUB_WORKFLOW:-} == "Cache Release Publish" ]] && \
   echo "c2a31bd63656d68c2dac5486f2acd435d936b970f83a0cf03ff50947e50b03ce  $transport/lean_module_remote.py" | sha256sum --check --status; then
  version=v0.1.1-pr.151.258.gb1b646bfb224
  sha=44839c037d73457811f1e6b4d05a602953277f2ab73375cefa232d71d3da5e4c
  cache=build/tools-releases
  archive="$cache/$sha.tar.gz"
  mkdir -p "$cache"
  if ! [[ -f "$archive" ]] || ! echo "$sha  $archive" | sha256sum --check --status; then
    tmp=$(mktemp "$cache/transport.XXXXXXXX")
    trap 'rm -f "$tmp"' EXIT
    curl --fail --silent --show-error --location --retry 3 \
      "https://github.com/the-omega-institute/trureturing-tools/releases/download/$version/trureturing-tools.tar.gz" -o "$tmp"
    echo "$sha  $tmp" | sha256sum --check --status
    mv "$tmp" "$archive"
  fi
  tar -xzf "$archive" "$transport/lean_module_remote.py"
  echo "Installed compiler Release transport $version (archive SHA-256 $sha)."
fi
