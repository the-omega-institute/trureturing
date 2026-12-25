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

# Inherit the pinned release in full, then append the registered project files.
mkdir "$scratch/default"
"$tool" init --host-root "$scratch/default" --locale zh-CN
"$tool" publish-rules --locale zh-CN > "$scratch/published.json"
jq -e --slurpfile catalog "$instructions/catalog.json" \
      --slurpfile registry .chrono-harness/filemap.trureturing.json \
      --slurpfile published "$scratch/published.json" \
      --slurpfile defaults "$scratch/default/$instructions/catalog.json" '
    $catalog[0].atoms as $atoms |
    $catalog[0].layouts[0].sections as $sections |
    [$published[0].rules[] | {id, requires: [], variants: [
        {locale: "zh-CN", source: {type: "inline", text: .text}}
    ]}] as $shared |
    ($shared | length) as $n |
    $atoms[$n:] as $project |
    [$registry[0].files[].path | select(startswith(".chrono-harness/instructions/") and endswith(".md"))] as $paths |
    ($defaults[0].locales[] | select(.id == "zh-CN")) as $locale |
    .catalog == ".chrono-harness/instructions/catalog.json" and
    .host_context == ".chrono-harness/USAGE.md" and
    (.outputs | length) == 1 and .outputs[0].path == "CLAUDE.md" and
    .outputs[0].format == "root-guide" and .outputs[0].locale == "zh-CN" and
    .outputs[0].layout == "workflow" and $catalog[0].layouts[0].id == "workflow" and
    .outputs[0].roots == [$atoms[].id] and [$sections[].atoms[]] == .outputs[0].roots and
    ($catalog[0].locales[0].root_frame | startswith($locale.root_frame)) and
    $catalog[0].locales[0].projection_notice == $published[0].notice and
    $n > 0 and $atoms[:$n] == $shared and
    $project[0].id == "project.entry" and $sections[-1].atoms == [$project[].id] and
    all($project[]; (.id | startswith("project.")) and (.variants | length) == 1 and
        .variants[0].locale == "zh-CN" and .variants[0].source.type == "file") and
    ([$project[].variants[0].source.path] | sort) == ($paths | sort)
' "$instructions/manifest.json" >/dev/null || {
    echo "Expected the complete published Chrono rules followed by all registered project files in one guide" >&2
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

# Compare the rendered default sections too, including headings and spacing.
jq -ne --rawfile native "$scratch/default/CLAUDE.md" --rawfile guide "$scratch/CLAUDE.md" '
    def body: split("\nhost_context: ") | select(length == 2) | .[1] | sub("^[^\\n]+\\n"; "");
    ($native | body | rtrimstr("<!-- chrono-instructions:end -->\n")) as $base |
    ($guide | body | split("\n# trureturing\n")) as $parts |
    ($parts | length) == 2 and $parts[0] == $base
' >/dev/null || {
    echo "Expected the default Chrono guide immediately before the trureturing section" >&2
    exit 1
}

CHRONO_PUBLIC_SH_ENTRY=$0 /bin/sh .chrono-harness/ci/launch-hosted.sh check-installation-v1 .chrono-harness/ci/installation-checks.json
