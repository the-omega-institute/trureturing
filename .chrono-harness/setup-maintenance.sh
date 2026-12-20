#!/bin/sh
set -eu
[ -z "${CI-}${GITHUB_ACTIONS-}" ] || exit 0
[ "${CHRONO_WORKTREE_TIMER-}" != off ] || exit 0
top=$(git rev-parse --show-toplevel) || exit $?
[ "$top" = "$(pwd -P)" ] || exit 0
metadata=$(git rev-parse --absolute-git-dir) || exit $?
common=$(git rev-parse --path-format=absolute --git-common-dir) || exit $?
[ -n "$common" ] && [ "$metadata" = "$common" ] || exit 0

# Worktree reads these inputs from the primary checkout's HEAD.
set -- .chrono-harness/config.json .chrono-harness/worktree.json .chrono-harness/cleanup.json .chrono-harness/maintenance-worker.toml
result=0
git ls-files --error-unmatch -- "$@" >/dev/null 2>&1 && git diff --quiet HEAD -- "$@" || result=$?
case $result in
    0) mise exec -- chrono-worktree host-maintenance-install --host-root . \
           --label-prefix chrono.worktree --worker-pin .chrono-harness/maintenance-worker.toml ;;
    1) printf '%s\n' 'Commit the maintenance inputs and rerun setup.' >&2 ;;
    *) exit "$result" ;;
esac
