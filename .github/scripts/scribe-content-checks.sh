#!/usr/bin/env bash
set -euo pipefail
TRURETURING_SCRIBE_CONTENT_ROOT=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd -P)
export TRURETURING_SCRIBE_CONTENT_ROOT
exec mise -q -C "$TRURETURING_SCRIBE_CONTENT_ROOT/Meta/scribe-content-checks" exec http:scribe-content-checks -- \
    /usr/bin/env -C "$PWD" scribe-content-checks "$@"
