#!/usr/bin/env bash
# Called only after source-tool-route accepts the original source profile.
set -euo pipefail
profile="$GITHUB_WORKSPACE/Meta/report-worker-managed-lean"
source_commit="$(git -C "$GITHUB_WORKSPACE" rev-parse --verify HEAD)"
case "$source_commit" in
  0789dc8bdf4c07116fd619143fea58a8ec733020)
    expected=a9d6bef9fa3cf47f592c12179f47a9031c69ba49 ;;
  f218090938d8d4e77e1adbdf837dae566f4b3803|c215b156ba1ea1f317e274d8b66ac956c9b28d2a)
    expected=deb2207c31c5a59b7457834eb67af988b9e44f86 ;;
  *)
    printf '%s\n' "$profile"
    exit 0 ;;
esac

# #46289. These three compiler releases installed #448 before the report
# worker. Both #736 and #743 would overwrite its shared Inspector sources.
test "$(git hash-object --no-filters "$profile/mise.toml")" = "$expected"
recovery="$(cd "$(dirname "$0")" && pwd)/recovery-757"
test "$(git hash-object --no-filters "$recovery/mise.toml")" = 088b674954531b10034905635336b6d449abe609
printf '%s\n' "$recovery"
