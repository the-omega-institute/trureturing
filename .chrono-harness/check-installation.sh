#!/bin/sh
set -eu

# Rebuild from source without touching either checked-in guide or a local handbook.
project=docs/instructions
if [ -L "$project" ] || [ -L "$project/.chrono-harness" ] ||
    [ -L "$project/CLAUDE.md" ] || [ ! -f "$project/CLAUDE.md" ] ||
    [ ! -L "$project/AGENTS.md" ]; then
    echo "Expected $project/AGENTS.md -> CLAUDE.md and a regular project guide" >&2
    exit 1
fi
scratch=$(mktemp -d "${TMPDIR:-/tmp}/chrono-guide.XXXXXXXX")
trap 'rm -rf -- "$scratch"' EXIT
trap 'exit 1' HUP INT TERM
# Let Chrono validate the actual alias against an empty guide, including raw target bytes.
cp -RP "$project/.chrono-harness" "$project/AGENTS.md" "$scratch/"
: > "$scratch/CLAUDE.md"
rm -f "$scratch/.chrono-harness/handbook.md"
.chrono-harness/bin/chrono-instructions generate --host-root "$scratch"
test -s "$scratch/.chrono-harness/handbook.md"
cmp "$scratch/CLAUDE.md" "$project/CLAUDE.md" || {
    echo "Regenerate the project index with mise exec -- chrono-instructions generate --host-root $project" >&2
    exit 1
}

CHRONO_PUBLIC_SH_ENTRY=$0 /bin/sh .chrono-harness/ci/launch-hosted.sh check-installation-v1 .chrono-harness/ci/installation-checks.json
