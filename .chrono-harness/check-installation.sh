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
instructions=.chrono-harness/instructions
tool=.chrono-harness/bin/chrono-instructions
if [ -e .chrono-harness/rules.json ] || [ -L .chrono-harness/rules.json ]; then
    echo "The local catalog cannot coexist with a rules subscription" >&2
    exit 1
fi

# Chrono accepts subsets and additional projections. This host publishes one
# guide with every registered project source and every shared ID, in order.
"$tool" publish-rules --locale zh-CN > "$scratch/published.json"
jq -e --slurpfile catalog "$instructions/catalog.json" \
      --slurpfile registry .chrono-harness/filemap.trureturing.json \
      --slurpfile published "$scratch/published.json" '
    ($catalog[0].atoms) as $atoms |
    [$registry[0].files[].path | select(startswith(".chrono-harness/instructions/") and endswith(".md"))] as $paths |
    [$atoms[] | select(.id | startswith("project.")) | .variants[] |
        select(.locale == "zh-CN" and .source.type == "file") | .source.path] as $inputs |
    .catalog == ".chrono-harness/instructions/catalog.json" and
    .host_context == ".chrono-harness/USAGE.md" and
    (.outputs | length) == 1 and .outputs[0].path == "CLAUDE.md" and
    .outputs[0].format == "root-guide" and .outputs[0].locale == "zh-CN" and
    .outputs[0].roots == [$atoms[].id] and .outputs[0].roots[0] == "project.entry" and
    ([$atoms[].id] | index("project.attribution") != null) and
    ($inputs | sort) == ($paths | sort) and
    [$atoms[].id | select(startswith("project.") | not)] == [$published[0].rules[].id]
' "$instructions/manifest.json" >/dev/null || {
    echo "Expected one complete root guide in catalog order with all registered sources and shared IDs" >&2
    exit 1
}
mkdir "$scratch/.chrono-harness"
cp -RP .chrono-harness/instructions .chrono-harness/USAGE.md "$scratch/.chrono-harness/"
cp -RP AGENTS.md "$scratch/"
: > "$scratch/CLAUDE.md"
"$tool" generate --host-root "$scratch"
cmp "$scratch/CLAUDE.md" CLAUDE.md || {
    echo "Regenerate CLAUDE.md with mise exec -- chrono-instructions generate --host-root ." >&2
    exit 1
}

CHRONO_PUBLIC_SH_ENTRY=$0 /bin/sh .chrono-harness/ci/launch-hosted.sh check-installation-v1 .chrono-harness/ci/installation-checks.json
