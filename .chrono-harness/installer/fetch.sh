#!/bin/sh
# Called before mise exists in CI. Keep each download private until its consumer exits.
fetch_release_asset() (
    component=$1 version=$2 asset=$3 expected=$4 file=$5
    url=https://github.com/chrono-harness/chrono-harness-$component/releases/download/$version/$asset
    curl -q --proto '=https' --proto-redir '=https' -fsSL -o "$file" "$url" || exit $?
    digest=$(shasum -a 256 < "$file") || exit $?
    if [ "${digest%% *}" != "$expected" ]; then
        printf 'SHA-256 mismatch for %s\n' "$asset" >&2
        exit 1
    fi
)

run_release_tool() (
    file=$(mktemp "${TMPDIR:-/tmp}/$3.XXXXXXXX") || exit $?
    trap 'rm -f -- "$file"' EXIT
    fetch_release_asset "$1" "$2" "$3" "$4" "$file" || exit $?
    shift 4
    chmod 700 "$file" || exit $?
    "$file" "$@"
)
