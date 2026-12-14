#!/usr/bin/env bash
set -euo pipefail

root="$(git rev-parse --show-toplevel)"
cd "$root"
profile="$root/Meta/compile-layer-verify"
if [[ ! -f "$profile/mise.toml" ]]; then
  echo 'Compiler-layer verification requires Meta/compile-layer-verify/mise.toml.' >&2
  exit 2
fi

tool=http:trureturing-compiled-judge-runtime
pinned_mise() {
  MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$root/Meta" \
    MISE_TRUSTED_CONFIG_PATHS="$profile" mise -C "$profile" "$@"
}
pinned_mise install "$tool"
verifier="$(pinned_mise which trureturing-compiled-judge-runtime --tool "$tool")"
exec "$verifier" --host-root "$root" verify-compile-layer "$@"
