#!/usr/bin/env bash
# Exercise the Bash recipes in the host Makefile and the pinned reader's shell.
set -euo pipefail

# The test doubles run through symlinks in the temporary checkout.
case "${0##*/}" in
  mise)
    case "$1 $2 $3 $4 $5" in
      '-C Meta/scoped-report-workspace exec http:trureturing-compiled-judge-runtime --')
        [[ $# == 7 && $6 == /usr/bin/which && $7 == trureturing-compiled-judge-runtime ]]
        printf '%s\n' "$PWD/report runtime" ;;
      '-C Meta/protected-report-inspector exec http:trureturing-lean-report --')
        shift 5
        exec "$@" ;;
      *) exit 64 ;;
    esac
    exit 0 ;;
  'report runtime')
    printf '%s\n' "$STRATALINT_REPORT_FACT_SELECTION" "$LEAN_REPORT" "$STRATALINT_LEAN_REPORT_LOG_DIR" "$@"
    exit "${MOCK_REPORT_STATUS:-0}" ;;
  report-supervisor.sh)
    printf '%s\n' "$STRATALINT_REPORT_FACT_SELECTION" "$@"
    exit 0 ;;
esac

host="$(pwd -P)"
reader="${1:?path to the pinned reader runtime}"
root="$(mktemp -d)"
trap 'rm -rf -- "$root"' EXIT
cd "$root"
root="$(pwd -P)"
script="$host/.github/scripts/test-scoped-report-entry.sh"
export LC_ALL=C PATH="$root:$PATH"
export STRATALINT_REPORT_FACT_SELECTION="$root/selected facts.json"
export LEAN_REPORT="$root/output report.json" STRATALINT_LEAN_REPORT_LOG_DIR="$root/work logs"
export TRURETURING_INTERFACE_INVENTORY='' TRURETURING_REG_MANIFEST=''
targets='Demo.Root Demo.Utility'
run_make() {
  make --no-print-directory -f "$host/Makefile" -o install-reg-interface "$@"
}

# Even skipping the prerequisite must not run scripts from the checkout.
for target in lean-report-scoped lean-cache-to-github-without-mathlib; do
  status=0
  run_make -o require-component "$target" LEAN_CACHE_PUBLISHER=bundle LEAN_CACHE_PUBLISH_ONLY=1 2>error || status=$?
  [[ $status == 2 ]]
  grep -q 'requires a component release' error
done

mkdir -p Meta/{scoped-report-workspace,protected-report-inspector}
touch Meta/{scoped-report-workspace,protected-report-inspector}/mise.toml
ln -s "$script" mise
ln -s "$script" 'report runtime'
status=0
MOCK_REPORT_STATUS=47 run_make lean-report-scoped "LEAN_TARGETS=$targets" >failed 2>error || status=$?
[[ $status == 2 ]]
grep -q 'Error 47' error
printf '%s\n' "$STRATALINT_REPORT_FACT_SELECTION" "$LEAN_REPORT" "$STRATALINT_LEAN_REPORT_LOG_DIR" \
  --host-root "$root" report "$targets" >expected
MOCK_REPORT_STATUS=0 run_make lean-report-scoped "LEAN_TARGETS=$targets" >actual
diff -u expected actual

# Preserve the reader package's supervisor, slot and producer argument contract.
mkdir -p tools/scripts/report
cp "${reader%/*}/tools/scripts/report/lean-report-scoped.sh" tools/scripts/report/
ln -s "$script" tools/scripts/report/report-supervisor.sh
printf '%s\n' "$STRATALINT_REPORT_FACT_SELECTION" --role lean-producer --lean-slot -- python3 -B \
  "$root/tools/lean-inspector/scoped.py" produce --repository "$root" --report "$LEAN_REPORT" \
  --targets "$targets" --log-dir "$STRATALINT_LEAN_REPORT_LOG_DIR" >expected
tools/scripts/report/lean-report-scoped.sh --targets "$targets" >actual
diff -u expected actual
