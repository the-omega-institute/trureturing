"""Render the public release history using GitHub publication events."""

import argparse
import json
import re
import subprocess
from pathlib import Path

REPO = "the-omega-institute/trureturing"
WEB = f"https://github.com/{REPO}"
SHA = r"[0-9a-f]{40}"
HASH = r"[0-9a-f]{64}"
MODULE = re.compile(rf"lean-modules-({SHA})(-report)?")
MARKERS = {"lean-modules-published": "", "lean-modules-published-report": "-report"}

# Keep the response small even when a module release has hundreds of shards.
RELEASE_FIELDS = """
.[] | select(.draft == false and .published_at != null) |
{tag: .tag_name, source: .target_commitish, published: .published_at,
 assets: [.assets[] | select(.state == "uploaded" and .size > 0) |
 select(.name == "index.json" or .name == "truth-release-publication.v1.json"
        or .name == "DAG.md" or (.name | test("^truth-release-[0-9a-f]{64}\\\\.tar\\\\.gz$"))
        or .name == "scribe-resources.zip" or .name == "StrataLint.Scribe.ResourceBundle.dll"
        or .name == "manifest.txt" or .name == "lean-build.tgz") |
 {name, available: .updated_at}]}
"""


def api(endpoint, fields):
    result = subprocess.check_output(
        ["gh", "api", "--paginate", f"repos/{REPO}/{endpoint}", "--jq", fields],
        text=True,
    )
    return [json.loads(line) for line in result.splitlines()]


def read_promotions(output):
    path = output / "promotions.json"
    # GitHub bounds its activity history. Keep earlier observed reference moves.
    promotions = json.loads(path.read_text()) if path.exists() else {}
    for ref, suffix in MARKERS.items():
        full_ref = f"refs/heads/{ref}"
        for event in api(f"activity?ref={full_ref}&per_page=100", ".[] | {ref, after, activity_type, timestamp}"):
            if event["ref"] != full_ref or event["activity_type"] not in {"branch_creation", "push", "force_push"}:
                continue
            if re.fullmatch(SHA, event["after"]):
                tag = f"lean-modules-{event['after']}{suffix}"
                when = event["timestamp"]
                promotions[tag] = min(when, promotions.get(tag, when))
    return promotions


def publication(release, promotions):
    tag = release["tag"]
    source = release["source"]
    if not re.fullmatch(SHA, source):
        return None
    assets = {asset["name"]: asset["available"] for asset in release["assets"]}
    if module := MODULE.fullmatch(tag):
        if module[1] != source or tag not in promotions or "index.json" not in assets:
            return None
        kind = "Module report" if module[2] else "Compiler cache"
        return promotions[tag], kind, source, tag
    if re.fullmatch(rf"truth-release-{HASH}", tag):
        required = [f"{tag}.tar.gz", "truth-release-publication.v1.json"]
        kind = "Truth bundle"
        # Earlier bundles carried the DAG inside the archive.
        optional = ["DAG.md"]
    elif re.fullmatch(rf"scribe-resources-{HASH}", tag):
        required = ["scribe-resources.zip"]
        optional = ["StrataLint.Scribe.ResourceBundle.dll"]
        kind = "Scribe resources"
    elif re.fullmatch(r"lean-cache-v1-[a-zA-Z0-9-]+", tag):
        required = ["manifest.txt", "lean-build.tgz"]
        optional = []
        kind = "Lean build cache"
    else:
        return None
    if not all(name in assets for name in required):
        return None
    when = max([release["published"], *(assets[n] for n in required + optional if n in assets)])
    return when, kind, source, tag


def render(releases, promotions):
    rows = sorted((row for release in releases if (row := publication(release, promotions))), reverse=True)
    parts = {}
    for release in releases:
        match = re.fullmatch(rf"(lean-modules-{SHA}(?:-report)?)-part-([0-9]+)", release["tag"])
        if match:
            parts.setdefault(match[1], []).append((int(match[2]), release["tag"]))
    lines = [
        "# Release history",
        "",
        "Each row links to a completed publication and its source commit. Times are in UTC, newest first.",
        "Compiler caches and module reports use the time their publication branch advanced. "
        "Bundles use the time the release and its published assets became available.",
        "",
        "| Published (UTC) | Release | Source |",
        "| --- | --- | --- |",
    ]
    for when, kind, source, tag in rows:
        timestamp = when.replace("T", " ").removesuffix("Z")
        links = [f"[{kind}]({WEB}/releases/tag/{tag})"]
        for number, part in sorted(parts.get(tag, [])):
            links.append(f"[part {number}]({WEB}/releases/tag/{part})")
        lines.append(f"| {timestamp} | {' · '.join(links)} | [`{source[:12]}`]({WEB}/commit/{source}) |")
    lines += ["", f"[Shared cache objects]({WEB}/releases?q=lean-cache-objects-v1) · "
              f"[Shared report cache]({WEB}/releases/tag/lean-report-cache-v1) · "
              f"[All GitHub Releases]({WEB}/releases)"]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="checkout of the publication-history branch")
    output = parser.parse_args().output
    promotions = read_promotions(output)
    releases = api("releases?per_page=100", RELEASE_FIELDS)
    page = render(releases, promotions)
    (output / "README.md").write_text(page)
    (output / "promotions.json").write_text(json.dumps(promotions, indent=2, sort_keys=True) + "\n")


if __name__ == "__main__":
    main()
