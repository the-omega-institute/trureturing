"""Render the existing compiler worker and the independently pinned admission CLI."""
import argparse
import json
import re
import tomllib
from pathlib import Path

WORKFLOW = ".github/workflows/ci-lean-generation-compile.yml"
PROFILE = "Meta/compiler-producer/mise.toml"
RUNTIME = "Meta/analysis-managed-lean/mise.toml"
SELECTOR = "Meta/analysis-managed-lean-selector/mise.toml"
LOCK = "Meta/tools-release.json"
PRODUCER = "Select the producer built for this source and parent attempt"
MANAGED = "Select the published compiler producer for the retired source"
INSTALL = "Install the source's pinned tools"
GROUP = "inputs.kind != 'report' && steps.assignment.outputs.assemble_only != 'true'"
FALLBACK = "steps.assignment.outputs.assemble_only != 'true' && steps.producer.outputs.ready != 'true'"
HAS_LOCK = "hashFiles('Meta/tools-release.json') != ''"
INSTALL_PRECONDITION = f"inputs.kind == 'report' || steps.assignment.outputs.assemble_only == 'true' || {HAS_LOCK}"
TOOL = "http:trureturing-compiler-producer"
PLATFORMS = {
    "linux-arm64": "linux-aarch64",
    "linux-x64": "linux-x86_64",
    "macos-arm64": "macos-aarch64",
}
LEAN_REPO = "the-omega-institute/trureturing-harness-lean"

PARENT_STEP = """      - name: Select the producer built for this source and parent attempt
        id: producer
        if: @GROUP@
        shell: bash
        env:
          MISE_OVERRIDE_CONFIG_FILENAMES: mise.toml
          MISE_CEILING_PATHS: ${{ github.workspace }}/reg-interface-workflow/Meta
          MISE_TRUSTED_CONFIG_PATHS: ${{ github.workspace }}/reg-interface-workflow/Meta/compiler-producer
        run: |
          bundle="$RUNNER_TEMP/compiler-parent/compiler-resume-plan-$COMPILER_PARENT_ATTEMPT/compiler-producer"
          profile="$GITHUB_WORKSPACE/reg-interface-workflow/Meta/compiler-producer"
          tool=http:trureturing-compiler-producer
          mise -C "$profile" install "$tool"
          cli="$(mise -C "$profile" which trureturing-compiler-publication --tool "$tool")"
          cd "$GITHUB_WORKSPACE"
          producer="$("$cli" admit-parent-producer "$bundle" "$GITHUB_WORKSPACE" "$COMPILER_PARENT_RUN" "$COMPILER_PARENT_ATTEMPT")"
          if [[ -n "$producer" ]]; then
            printf 'STRATALINT_LEAN_PRODUCER_DLL=%s\\n' "$producer" >> "$GITHUB_ENV"
            printf 'ready=true\\n' >> "$GITHUB_OUTPUT"
          fi
""".replace("@GROUP@", GROUP)

MANAGED_STEP = """      - name: Select the published compiler producer for the retired source
        if: @GROUP@ && steps.producer.outputs.ready != 'true' && @NO_LOCK@
        shell: bash
        env:
          MISE_OVERRIDE_CONFIG_FILENAMES: mise.toml
          MISE_CEILING_PATHS: ${{ github.workspace }}/reg-interface-workflow/Meta
          MISE_TRUSTED_CONFIG_PATHS: ${{ github.workspace }}/reg-interface-workflow/Meta/analysis-managed-lean:${{ github.workspace }}/reg-interface-workflow/Meta/analysis-managed-lean-selector
        run: |
          profile="$GITHUB_WORKSPACE/reg-interface-workflow/Meta/analysis-managed-lean"
          selector_profile="$GITHUB_WORKSPACE/reg-interface-workflow/Meta/analysis-managed-lean-selector"
          tool=http:trureturing-compiled-judge-runtime
          mise -C "$profile" install "$tool"
          mise -C "$selector_profile" install "$tool"
          runtime="$(mise -C "$profile" which trureturing-compiled-judge-runtime --tool "$tool")"
          selector="$(mise -C "$selector_profile" which trureturing-compiled-judge-runtime --tool "$tool")"
          producer="$("$selector" managed-lean-path --runtime "$runtime")"
          printf 'STRATALINT_LEAN_PRODUCER_DLL=%s\\n' "$producer" >> "$GITHUB_ENV"
""".replace("@GROUP@", GROUP).replace("@NO_LOCK@", HAS_LOCK.replace("!=", "=="))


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
    require(body(parent) == original_script, "Protected base changed the parent producer shell")
    historical = block(data, "if: " + FALLBACK)
    require('make -C tools dotnet DOTNET_PROJECT="$project"' in historical, "Base changed the historical fallback")
    updated_fallback = replace(historical, "if: " + FALLBACK,
                               f"if: {FALLBACK} && (inputs.kind == 'report' || {HAS_LOCK})")
    install = block(data, "name: " + INSTALL)
    guards = [line for line in install.splitlines() if line.startswith("        if:")]
    if guards:
        require(guards == [f"        if: {HAS_LOCK}"], "Source installer gained an unfamiliar condition")
        updated_install = install
    else:
        updated_install = replace(install, "        env:\n",
                                  f"        if: {INSTALL_PRECONDITION}\n        env:\n")
    data = replace(data, "            /" + PROFILE + "\n", "".join(
        "            /" + path + "\n" for path in (PROFILE, RUNTIME, SELECTOR)))
    data = replace(data, install, updated_install)
    data = replace(data, parent + historical, PARENT_STEP + updated_fallback + MANAGED_STEP)
    return data


def release_profile(receipt):
    source, tag, assets = (receipt[field] for field in ("source", "tag", "assets"))
    stem = "compiler-cache-v"
    require(receipt["repo"] == LEAN_REPO and receipt["issue"] == 265 and receipt["attempt"] == 1,
            "Wrong upstream source or attempt")
    require(re.fullmatch(r"[0-9a-f]{40}", source) and
            re.fullmatch(r"compiler-cache-v[0-9]+\.[0-9]+\.[0-9]+[-.0-9A-Za-z]*", tag), "Invalid release identity")
    names = {platform: f"trureturing-compiler-cache-{suffix}.tar.gz"
             for platform, suffix in PLATFORMS.items()}
    require(set(assets) == set(names.values()), "Expected all three packaged native platforms")
    profile = (f'# Source {source}\n[tools."{TOOL}"]\n'
               f'version = "{tag.removeprefix(stem)}"\nstrip_components = 1\nbin_path = "bin"\n')
    for platform, name in names.items():
        digest = assets[name]
        require(re.fullmatch(r"[0-9a-f]{64}", digest), f"Invalid digest for {name}")
        profile += (f'\n[tools."{TOOL}".platforms.{platform}]\n'
                    f'url = "https://github.com/{LEAN_REPO}/releases/download/{tag}/{name}"\n'
                    f'checksum = "sha256:{digest}"\n')
    require(set(tomllib.loads(profile)["tools"][TOOL]["platforms"]) == set(PLATFORMS),
            "Incomplete mise profile")
    return profile


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workflow", type=Path)
    parser.add_argument("original_parent_step", type=Path)
    parser.add_argument("release_receipt", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    for path, text in {
        WORKFLOW: render(args.workflow.read_text(), args.original_parent_step.read_text()),
        PROFILE: release_profile(json.loads(args.release_receipt.read_bytes())),
    }.items():
        out = args.output / path
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text)
