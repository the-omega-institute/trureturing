#!/usr/bin/env bash
set -euo pipefail

driver="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd -P)"
mode="${LEAN_CACHE_MODE:-production}"
args=(publish --repository . --mode "$mode" --prepare-only)
if [[ "$mode" == verification ]]; then
  args+=(--source-ref "${GITHUB_REF:?}" --source-commit "${GITHUB_SHA:?}")
fi
if [[ "${LEAN_CACHE_INDEXED:-0}" == 1 ]]; then args+=(--indexed); fi
export FULL_BUILD=1 PYTHONUNBUFFERED=1 STRATALINT_ACCEPT_COLD_BUILD=1
if [[ -f "$driver/Meta/sparse-compiler-handoff/mise.toml" && ( -n "${LEAN_CACHE_SPARSE_PLAN:-}" ||
      -e .lake/lean-release-sparse-plan.json || -L .lake/lean-release-sparse-plan.json ) ]]; then
  printf 'SPARSE_COMPILER_PREPARE %s %s\n' "$mode" "$(git rev-parse --verify HEAD)"
  export MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$driver/Meta" MISE_ACTIVATE_AGGRESSIVE=1
  exec bash "$driver/.github/actions/lean-compile-layer/measure.sh" --compile \
    mise -C "$driver/Meta/sparse-compiler-handoff" exec http:trureturing-compiler-cache -- \
    /usr/bin/env -C "$PWD" trureturing-compiler-publication prepare-sparse-base "$mode"
fi
if [[ "$mode" == verification && "${LEAN_CACHE_INDEXED:-0}" == 1 && "$PWD" -ef "$driver" &&
      -z "${LEAN_CACHE_SPARSE_PLAN:-}" && ! -e .lake/lean-release-sparse-plan.json &&
      ! -L .lake/lean-release-sparse-plan.json && -f "$driver/Meta/verified-release-compiler/mise.toml" ]]; then
  export MISE_ACTIVATE_AGGRESSIVE=1
  exec bash "$driver/.github/actions/lean-compile-layer/measure.sh" --compile \
    mise -C "$driver/Meta/verified-release-compiler" exec http:trureturing-compiled-judge-runtime -- \
    /usr/bin/env -C "$PWD" trureturing-compiled-judge-runtime --host-root "$PWD" prepare-verified-release
fi
exec bash "$driver/.github/actions/lean-compile-layer/measure.sh" --compile \
  bash "$driver/tools/scripts/worktree/lean-cache-publish.sh" "${args[@]}"
