#!/usr/bin/env bash
set -euo pipefail

root="$(pwd -P)"
tool=http:trureturing-compiled-judge-runtime
export MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml MISE_CEILING_PATHS="$root/Meta"
export MISE_ACTIVATE_AGGRESSIVE=1 MISE_TRUSTED_CONFIG_PATHS="$root/Meta"
profile="$root/Meta/compiler-release-startup"
mise -C "$profile" install "$tool" >&2
runtime="$(mise -C "$profile" which trureturing-compiled-judge-runtime --tool "$tool")"
exec "$runtime" --host-root "$root" release-startup "$@"
