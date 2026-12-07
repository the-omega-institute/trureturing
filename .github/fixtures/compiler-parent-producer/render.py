"""Render the existing compiler worker and the independently pinned admission CLI."""
import argparse
import json
import re
import tomllib
from pathlib import Path

WORKFLOW = ".github/workflows/ci-lean-generation-compile.yml"
PROFILE = "Meta/compiler-producer/mise.toml"
RUNTIME = "Meta/lean-cache-ensure/mise.toml"
SELECTOR = "Meta/analysis-managed-lean-selector/mise.toml"
LOCK = "Meta/tools-release.json"
FILEMAP = "Meta/FILEMAP.toml"
PRODUCER = "Select the producer built for this source and parent attempt"
MANAGED = "Select the published compiler producer for the retired source"
INSTALL = "Install the source's pinned tools"
GROUP = "inputs.kind != 'report' && steps.assignment.outputs.assemble_only != 'true'"
FALLBACK = "steps.assignment.outputs.assemble_only != 'true' && steps.producer.outputs.ready != 'true'"
HAS_LOCK = "hashFiles('Meta/tools-release.json') != ''"
MAKE_CONDITION = f"{FALLBACK} && {HAS_LOCK}"
MANAGED_CONDITION = f"{GROUP} && steps.producer.outputs.ready != 'true' && {HAS_LOCK.replace('!=', '==')}"
DRIVER = "Meta/compiler-worker-selection/mise.toml"
DRIVER_TOOL = "http:trureturing-compiler-worker-selection"
APP = "trureturing-compiler-publication"
PARENT_COMMAND = "select-worker-parent"
MANAGED_COMMAND = "select-worker-managed"
TOOL = "http:trureturing-compiler-producer"
PLATFORMS = {
    "linux-arm64": "linux-aarch64",
    "linux-x64": "linux-x86_64",
    "macos-arm64": "macos-aarch64",
}
LEAN_REPO = "the-omega-institute/trureturing-harness-lean"

DRIVER_ENV = """        shell: bash
        env:
          MISE_OVERRIDE_CONFIG_FILENAMES: mise.toml
          MISE_CEILING_PATHS: ${{ github.workspace }}/reg-interface-workflow/Meta
          MISE_TRUSTED_CONFIG_PATHS: ${{ github.workspace }}/reg-interface-workflow/Meta/compiler-worker-selection
          MISE_ACTIVATE_AGGRESSIVE: "1"
          MISE_AUTO_INSTALL: "1"
        run: |
          driver="$GITHUB_WORKSPACE/reg-interface-workflow/Meta/compiler-worker-selection"
"""

PARENT_STEP = f"""      - name: {PRODUCER}
        id: producer
        if: {GROUP}
""" + DRIVER_ENV + f"""          profile="$GITHUB_WORKSPACE/reg-interface-workflow/Meta/compiler-producer"
          bundle="$RUNNER_TEMP/compiler-parent/compiler-resume-plan-$COMPILER_PARENT_ATTEMPT/compiler-producer"
          producer="$(mise -C "$driver" exec {DRIVER_TOOL} -- /usr/bin/env -C "$GITHUB_WORKSPACE" \\
            {APP} {PARENT_COMMAND} "$profile" "$bundle" "$GITHUB_WORKSPACE" "$COMPILER_PARENT_RUN" "$COMPILER_PARENT_ATTEMPT")"
          if [[ -n "$producer" ]]; then
            printf 'STRATALINT_LEAN_PRODUCER_DLL=%s\\n' "$producer" >> "$GITHUB_ENV"
            printf 'ready=true\\n' >> "$GITHUB_OUTPUT"
          fi
"""

MANAGED_STEP = f"""      - name: {MANAGED}
        if: {MANAGED_CONDITION}
""" + DRIVER_ENV + f"""          profile="$GITHUB_WORKSPACE/Meta/lean-cache-ensure"
          selector_profile="$GITHUB_WORKSPACE/reg-interface-workflow/Meta/analysis-managed-lean-selector"
          producer="$(mise -C "$driver" exec {DRIVER_TOOL} -- /usr/bin/env -C "$GITHUB_WORKSPACE" \\
            {APP} {MANAGED_COMMAND} "$profile" "$selector_profile")"
          printf 'STRATALINT_LEAN_PRODUCER_DLL=%s\\n' "$producer" >> "$GITHUB_ENV"
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replace(data, old, new):
    require(data.count(old) == 1, f"Expected one workflow anchor {old!r}")
    return data.replace(old, new, 1)


def block(data, label):
    anchor = "      - " + label + "\n"
    require(data.count(anchor) == 1, f"Expected one step {label}")
    start = data.index(anchor)
    end = data.find("\n      - ", start + len(anchor))
    require(end != -1, f"Missing following step after {label}")
    return data[start:end + 1]


def body(step):
    anchor = "        run: |\n"
    require(anchor in step, "Expected a literal shell step")
    return "".join(line.removeprefix(" " * 10) for line in step.split(anchor, 1)[1].splitlines(True))


def render(data, original_script):
    parent = block(data, "name: " + PRODUCER)
    require(body(parent) == original_script and f"        if: {GROUP}\n" in parent,
            "Protected base changed the parent producer step")
    historical = block(data, "if: " + FALLBACK)
    require('make -C tools dotnet DOTNET_PROJECT="$project"' in historical, "Base changed the historical fallback")
    updated_fallback = replace(historical, "if: " + FALLBACK,
                               f"if: {MAKE_CONDITION}")
    install = block(data, "name: " + INSTALL)
    guards = [line for line in install.splitlines() if line.startswith("        if:")]
    if guards:
        require(guards == [f"        if: {HAS_LOCK}"], "Source installer gained an unfamiliar condition")
        updated_install = install
    else:
        updated_install = replace(install, "        env:\n",
                                  f"        if: {HAS_LOCK}\n        env:\n")
    data = replace(data, "            /" + PROFILE + "\n", "".join(
        "            /" + path + "\n" for path in (PROFILE, DRIVER, SELECTOR)))
    data = replace(data, install, updated_install)
    data = replace(data, parent + historical, PARENT_STEP + updated_fallback + MANAGED_STEP)
    return data


def register_profile(data):
    anchor = '  { pattern = "Meta/compiler-supervisor/mise.toml",'
    entry, = [line for line in data.splitlines(keepends=True) if line.startswith(anchor)]
    require(DRIVER not in data, "The worker selector already has a FILEMAP entry")
    registered = replace(data, entry, entry + entry.replace("Meta/compiler-supervisor/mise.toml", DRIVER))
    patterns = [row["pattern"] for row in tomllib.loads(registered)["files"]]
    require(patterns == sorted(patterns) and patterns.count(DRIVER) == 1,
            "Worker selector registration must preserve FILEMAP ordering")
    return registered


def release_profile(receipt, tool=TOOL):
    source, tag, assets = (receipt[field] for field in ("source", "tag", "assets"))
    stem = "compiler-cache-v"
    require(receipt["repo"] == LEAN_REPO and receipt["attempt"] == 1 and
            (receipt["issue"] == 265 if tool == TOOL else receipt["issue"] in (265, 270)),
            "Wrong upstream source or attempt")
    require(re.fullmatch(r"[0-9a-f]{40}", source) and
            re.fullmatch(r"compiler-cache-v[0-9]+\.[0-9]+\.[0-9]+[-.0-9A-Za-z]*", tag), "Invalid release identity")
    names = {platform: f"trureturing-compiler-cache-{suffix}.tar.gz"
             for platform, suffix in PLATFORMS.items()}
    require(set(assets) == set(names.values()), "Expected all three packaged native platforms")
    profile = (f'# Source {source}\n[tools."{tool}"]\n'
               f'version = "{tag.removeprefix(stem)}"\nstrip_components = 1\nbin_path = "bin"\n')
    for platform, name in names.items():
        digest = assets[name]
        require(re.fullmatch(r"[0-9a-f]{64}", digest), f"Invalid digest for {name}")
        profile += (f'\n[tools."{tool}".platforms.{platform}]\n'
                    f'url = "https://github.com/{LEAN_REPO}/releases/download/{tag}/{name}"\n'
                    f'checksum = "sha256:{digest}"\n')
    require(set(tomllib.loads(profile)["tools"][tool]["platforms"]) == set(PLATFORMS),
            "Incomplete mise profile")
    return profile


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("workflow", "original_parent_step", "payload_receipt", "selector_receipt", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    for path, text in {
        WORKFLOW: render(args.workflow.read_text(), args.original_parent_step.read_text()),
        PROFILE: release_profile(json.loads(args.payload_receipt.read_bytes())),
        DRIVER: release_profile(json.loads(args.selector_receipt.read_bytes()), DRIVER_TOOL),
    }.items():
        out = args.output / path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text)
