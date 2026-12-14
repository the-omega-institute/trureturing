#!/usr/bin/env bash
set -euo pipefail

# The dependency cache may contain mathlib sources with only a subset of their oleans.
receipt="$RUNNER_TEMP/lean-compile-dependencies.log"
make lean-cache-ensure FULL_BUILD=1 | tee "$receipt"
if ! sed -n 's/^LEAN_CACHE //p' "$receipt" | jq -se 'any(.[]; .mathlib_missing_olean_files == 0 and .mathlib_olean_state == "warm")' >/dev/null; then
  if [[ ! -e Meta/tools-release.json && -f Meta/lean-cache-ensure/mise.toml ]]; then
    MISE_ACTIVATE_AGGRESSIVE=1 mise -C Meta/lean-cache-ensure exec http:trureturing-compiled-judge-runtime -- /usr/bin/env -C "$PWD" trureturing-compiled-judge-runtime --host-root "$PWD" fetch-mathlib
  else
    bash tools/scripts/worktree/lean-cache-run.sh lake exe cache get
  fi
fi

if [[ -f Meta/omegamath-release.json ]]; then
  export MISE_ACTIVATE_AGGRESSIVE=1
  mise -C Meta/omegamath-verifier install http:trureturing-omega-release http:chrono-distribution
  mise -C Meta/omegamath-verifier exec http:trureturing-omega-release http:chrono-distribution -- \
    /usr/bin/env -C "$PWD" trureturing-omega-release --install-only
  lake -d tools/lean-inspector-reg --no-cache build @omegamath/{OmegaBuild,OmegaInit,OmegaMathlib,OmegaMath}
  echo "ROW20_OMEGA_FACETS source=$(git rev-parse HEAD)"
fi
