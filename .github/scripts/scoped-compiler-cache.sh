#!/usr/bin/env bash
# Install the pinned module restore adapter for this single indexed fetch.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd -P)
asset=chrono-cache-macos-aarch64
digest=e3e0cacaa5b4f6bd4adf8c6f690c9be337d082d74991626b13075f528b2cd4a4
case "$(uname -s)/$(uname -m)" in
    Darwin/arm64) ;;
    Linux/x86_64)
        asset=chrono-cache-linux-x86_64
        digest=fdec498165398fd59243e2f5b0a026cf9a0d6c5fd1be1055468c551e5130142f ;;
    Linux/aarch64|Linux/arm64)
        asset=chrono-cache-linux-aarch64
        digest=181ba92dbb791c1e2c4c7cd6999a1419bdb1a41d45bd1916102681ecd8aaf6fa ;;
    *) exec /bin/bash "$root/tools/scripts/worktree/lean-cache-publish.sh" "$@" ;;
esac
revision=684da195b5b7fab5e6a10de6f8af7952c3609934
cache="$root/build/lean-compiler-cache-component"
repository="$cache/$revision.git"
mkdir -p "$cache"
stage=$(mktemp -d "$cache/run.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
archive_source() {
    git --no-replace-objects --git-dir="$1" fsck --full --no-dangling "$revision" >/dev/null &&
        git --no-replace-objects --git-dir="$1" archive --format=tar "$revision" >"$stage/source.tar"
}
if [[ ! -d "$repository" ]] || ! archive_source "$repository"; then
    git init --quiet --bare "$stage/repository"
    git --git-dir="$stage/repository" fetch --quiet --depth=1 \
        https://github.com/the-omega-institute/trureturing-harness-lean.git "$revision:refs/heads/source"
    archive_source "$stage/repository"
    # Concurrent first installs publish the same object database.
    python3 -I -c 'import errno, os, sys
try:
    os.rename(sys.argv[1], sys.argv[2])
except OSError as error:
    if error.errno not in (errno.EEXIST, errno.ENOTEMPTY):
        raise' "$stage/repository" "$repository"
fi

mkdir "$stage/source"
tar -xf "$stage/source.tar" -C "$stage/source"
(
    cd "$stage/source/compiler-cache"
    cargo build --locked --release --target-dir "$stage/target"
    install -m 755 "$stage/target/release/trureturing-compiler-cache" .
)

export TRURETURING_COMPILER_CACHE_COMPONENT="$stage/source/compiler-cache"
planner="$TRURETURING_COMPILER_CACHE_COMPONENT/chrono-cache"
# Copy and verify cached release bytes in private storage before each execution.
if ! cp "$cache/$digest" "$planner" 2>/dev/null || ! echo "$digest  $planner" | shasum -a 256 --check --status; then
    curl --fail --silent --show-error --location \
        "https://github.com/chrono-harness/chrono-harness-cache/releases/download/v0.1.10-alpha.1/$asset" -o "$planner"
    echo "$digest  $planner" | shasum -a 256 --check --status
    cp "$planner" "$stage/download"
    mv -f "$stage/download" "$cache/$digest"
fi
chmod 755 "$planner"
/bin/bash "$root/tools/scripts/worktree/lean-cache-publish.sh" "$@"
