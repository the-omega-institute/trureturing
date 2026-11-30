#!/usr/bin/env bash
# Install the scoped producer at its host pin. The existing Lake workspace supplies module facts.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd -P)
targets=${1:?expected Lean module targets}
[[ "$targets" =~ [^[:space:]] ]] || { echo 'Expected nonempty Lean module targets' >&2; exit 2; }
revision=72c3aad7122f02018ab5f13fd87541d3732ac0a8
cache="$root/build/lean-inspector-component"
component="$cache/$revision"
mkdir -p "$cache"
if [[ ! -d "$component" ]]; then
    stage=$(mktemp -d "$cache/install.XXXXXXXX")
    trap 'rm -rf -- "$stage"' EXIT
    git init --quiet "$stage/source"
    git -C "$stage/source" fetch --quiet --depth=1 \
        https://github.com/the-omega-institute/trureturing-harness-lean.git "$revision"
    git -C "$stage/source" checkout --quiet --detach "$revision"
    (
        cd "$stage/source"
        cargo build --locked --release --manifest-path scoped-report/Cargo.toml --target-dir "$stage/target"
        mkdir -p tools/lean-inspector/bin
        install -m 755 "$stage/target/release/trureturing-scoped-report" tools/lean-inspector/bin/
    )
    rm -rf -- "$stage/target"
    # An installer with the same source may have won the rename.
    python3 -I -c 'import errno, os, sys
try:
    os.rename(sys.argv[1], sys.argv[2])
except OSError as error:
    if error.errno not in (errno.EEXIST, errno.ENOTEMPTY):
        raise' "$stage/source" "$component"
    rm -rf -- "$stage"
    trap - EXIT
fi
[[ "$(git -C "$component" rev-parse HEAD)" == "$revision" ]]
git -C "$component" diff --exit-code --quiet "$revision" --
args=(produce --repository "$root" --report "${LEAN_REPORT:-$root/.lake/build/stratalint/scoped-lean-report.json}" --targets "$targets")
if [[ -n ${STRATALINT_LEAN_REPORT_LOG_DIR:-} ]]; then args+=(--log-dir "$STRATALINT_LEAN_REPORT_LOG_DIR"); fi
exec "$root/tools/scripts/report/report-supervisor.sh" --role lean-producer --lean-slot -- \
    python3 -B "$component/tools/lean-inspector/scoped.py" "${args[@]}"
