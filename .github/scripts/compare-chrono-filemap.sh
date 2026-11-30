#!/usr/bin/env bash
# Replay one registered unit using the installed Chrono execution and receipt APIs.
set -euo pipefail

base=${CI_BASE:?}
candidate=${GITHUB_SHA:?}
selection=${FILEMAP_HIT:?}
native=${FILEMAP_RESULT:?}
state=.chrono-harness/state/filemap
mkdir -p "$state"
report="$state/check.json"
routes=$(command -v chrono-judge-routes)
routes_sha=$(shasum -a 256 "$routes" | cut -d' ' -f1)
run="${GITHUB_RUN_ID:?}-${GITHUB_RUN_ATTEMPT:?}"

test "$(git rev-parse --verify HEAD)" = "$candidate"
if ! git cat-file -e "$base^{commit}" 2>/dev/null; then
  git fetch --no-tags --depth=1 "${GITHUB_SERVER_URL:?}/${GITHUB_REPOSITORY:?}.git" "$base"
  git cat-file -e "$base^{commit}"
fi
contract=$(shasum -a 256 Meta/ci-units.json | cut -d' ' -f1)
jq -n --arg base "$base" --arg candidate "$candidate" --arg run "$run" --arg contract "$contract" \
  '{base:$base,candidate:$candidate,unit:"filemap",run:$run,contract_sha256:$contract}' > "$state/binding.json"

# Both runners consume the candidate unit through its existing registry-backed entry.
jq -n --slurpfile binding "$state/binding.json" --arg report "$report" --argjson hit "$selection" '{
  graph: {
    selected: (if $hit then ["filemap"] else [] end),
    plans: {filemap:{operations:["check.filemap"],timeout_seconds:7200,output_limit_bytes:4194304}},
    methods: {"check.filemap":[{owner:"filemap",operation:"check.filemap",tool:"make",argv:["ci-unit","UNIT=filemap"]}]},
    execute: {filemap:"check.filemap"}
  },
  binding:$binding[0],report_path:$report,
  declarations:[{id:"make",program:"make",version_argv:["--version"]}],
  environment:{PATH:env.PATH, HOME:env.HOME, CI:"true", STRATALINT_CACHE_WRITES:"false", DOTNET_CLI_UI_LANGUAGE:"en-US"},
  reused:{},scheduling:null
}' | chrono-judge-routes prepare-scoped-plan-v1 > "$state/plan.json"

jq -n --slurpfile plan "$state/plan.json" --slurpfile binding "$state/binding.json" --arg report "$report" \
  '{plan:$plan[0],binding:$binding[0],report_path:$report}' |
  chrono-judge-routes check-scoped-plan-v1 > "$state/identity.json"
if [[ "$selection" == false ]]; then
  jq -e '.selected == {} and .operations == []' "$state/plan.json"
  test "$native" = skipped
  exit
fi

jq -n --slurpfile plan "$state/plan.json" --arg executable "$routes" --arg sha "$routes_sha" \
  '{plan:$plan[0],routes:{executable:$executable,sha256:$sha,timeout_seconds:120,output_limit_bytes:8388608}}' |
  chrono-judge-projects execute-plan-v1 > "$report"
jq -n --slurpfile plan "$state/plan.json" --slurpfile report "$report" \
  '{plan:$plan[0],receipts:($report[0].results.executed | map({key:.operation,value:.receipt}) | from_entries)}' |
  chrono-judge-routes check-plan-receipts-v1 > "$state/receipt-check.json"
jq -e --slurpfile binding "$state/identity.json" \
  '.plan == $binding[0].plan and .operations == {"check.filemap":null}' "$state/receipt-check.json"
jq -e --arg native "$native" --arg native_unit "${FILEMAP_NATIVE_UNIT-}" '
  .diagnostic_error == null and .results.blocked == [] and
  (.results.executed | length == 1) and .results.executed[0].operation == "check.filemap" and
  ((.results.tests == {filemap:"passed"} and .results.executed[0].receipt.process.exit_code == 0 and $native == "success" and $native_unit == "filemap")
    or (.results.tests == {filemap:"failed"} and (.results.executed[0].receipt.process.exit_code | type == "number" and . != 0) and $native == "failure"))
' "$report"
