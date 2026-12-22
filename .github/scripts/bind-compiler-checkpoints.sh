#!/usr/bin/env bash
set -euo pipefail
publisher=$(cd "$(dirname "$0")/../.." && pwd)
# Bind only compiler checkpoint commands to the protected workflow.
# Assignment and other commands must still run the source action.
cache_action=.github/actions/lean-cache-shards
if [[ -f "$publisher/$cache_action/run.mjs" && -f "$cache_action/run.mjs" ]] &&
   ! cmp -s "$cache_action/run.mjs" "$publisher/$cache_action/run.mjs"; then
  if [[ ! -f "$cache_action/source-run.mjs" ]]; then
    mv "$cache_action/run.mjs" "$cache_action/source-run.mjs"
  fi
  ln -sfn "$publisher/$cache_action/run.mjs" "$cache_action/checkpoint-run.mjs"
  cat > "$cache_action/run.mjs" <<'JS'
if (process.argv[2]?.startsWith('compiler-cache-')) await import('./checkpoint-run.mjs');
else await import('./source-run.mjs');
JS
fi
test -f "$publisher/$cache_action/run.mjs"
