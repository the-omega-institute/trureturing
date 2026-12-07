#!/usr/bin/env bash
# Install the source's pinned build tools and prime the owner's transport if the pins differ.
set -euo pipefail
archive=$(mktemp)
trap 'rm -f "$archive"' EXIT

install_pin() {
  local root=$1 version digest url
  shift
  version=$(jq -er '.version | select(test("^v[0-9]+[.][0-9]+[.][0-9]+(-[0-9A-Za-z.-]+)?$"))' "$root/Meta/tools-release.json")
  digest=$(jq -er '.sha256 | select(test("^[0-9a-f]{64}$"))' "$root/Meta/tools-release.json")
  if [[ -f "$root/build/tools-releases/$digest.tar.gz" ]]; then
    python3 "$root/.github/scripts/install-tools.py" "$@"
    return
  fi
  url="https://github.com/the-omega-institute/trureturing-tools/releases/download/$version/trureturing-tools.tar.gz"
  curl --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
    --retry 3 --max-time 90 --output "$archive" "$url?report_refresh=$(date +%s%N)"
  python3 "$root/.github/scripts/install-tools.py" --archive "$archive" "$@"
}

install_pin "$PWD"
if [[ ${1:-} == --source-only ]]; then
  exit 0
fi
publisher=$(cd "$(dirname "$0")/../.." && pwd)
if ! cmp -s Meta/tools-release.json "$publisher/Meta/tools-release.json"; then
  install_pin "$publisher" --cache-revision HEAD
fi
