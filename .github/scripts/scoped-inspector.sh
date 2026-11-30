#!/usr/bin/env bash
# Cache the pinned Git objects. Each report runs an assembler built from their source.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd -P)
targets=${1:?expected Lean module targets}
[[ "$targets" =~ [^[:space:]] ]] || { echo 'Expected nonempty Lean module targets' >&2; exit 2; }
revision=72c3aad7122f02018ab5f13fd87541d3732ac0a8
cache="$root/build/lean-inspector-component"
repository="$cache/$revision.git"
mkdir -p "$cache"
stage=$(mktemp -d "$cache/run.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
archive_source() {
    git --no-replace-objects --git-dir="$1" archive "$revision" >"$stage/source.tar"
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
    cd "$stage/source"
    cargo build --locked --release --manifest-path scoped-report/Cargo.toml --target-dir "$stage/target"
    mkdir -p tools/lean-inspector/bin
    install -m 755 "$stage/target/release/trureturing-scoped-report" tools/lean-inspector/bin/
)
args=(produce --repository "$root" --report "${LEAN_REPORT:-$root/.lake/build/stratalint/scoped-lean-report.json}" --targets "$targets")
if [[ -n ${STRATALINT_LEAN_REPORT_LOG_DIR:-} ]]; then args+=(--log-dir "$STRATALINT_LEAN_REPORT_LOG_DIR"); fi
"$root/tools/scripts/report/report-supervisor.sh" --role lean-producer --lean-slot -- \
    python3 -B "$stage/source/tools/lean-inspector/scoped.py" "${args[@]}"
