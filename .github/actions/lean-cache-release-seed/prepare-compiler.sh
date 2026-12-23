#!/usr/bin/env bash
set -euo pipefail

driver="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../.." && pwd -P)"
# Resolve the pinned package in the driver while compiling the selected checkout.
compiler="$(MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$driver/Meta" MISE_ACTIVATE_AGGRESSIVE=1 \
  mise -C "$driver/Meta/sparse-compiler-handoff" exec http:trureturing-compiler-cache -- \
  sh -c 'command -v trureturing-compiler-publication')"
exec bash "$driver/.github/actions/lean-compile-layer/measure.sh" --compile \
  "$compiler" prepare-release-compiler "$driver"
