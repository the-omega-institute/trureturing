#!/bin/sh
set -eu

# Rebuild the only guide from registered sources without modifying the checkout.
test -L AGENTS.md && test -f CLAUDE.md && test ! -L CLAUDE.md || {
    echo "Expected AGENTS.md -> CLAUDE.md and a regular root guide" >&2
    exit 1
}
scratch=$(mktemp -d "${TMPDIR:-/tmp}/chrono-guide.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$scratch/.chrono-harness"
cp -RP .chrono-harness/instructions .chrono-harness/USAGE.md "$scratch/.chrono-harness/"
cp -RP AGENTS.md "$scratch/"
: > "$scratch/CLAUDE.md"
.chrono-harness/bin/chrono-instructions generate --host-root "$scratch"
cmp "$scratch/CLAUDE.md" CLAUDE.md || {
    echo "Regenerate CLAUDE.md with mise exec -- chrono-instructions generate --host-root ." >&2
    exit 1
}

CHRONO_PUBLIC_SH_ENTRY=$0 /bin/sh .chrono-harness/ci/launch-hosted.sh check-installation-v1 .chrono-harness/ci/installation-checks.json
