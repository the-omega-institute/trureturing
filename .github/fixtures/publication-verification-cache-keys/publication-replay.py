"""Execute the shell programs extracted from the publication workflow revisions."""
import argparse
import json
import os
import re
from pathlib import Path
import subprocess
import tempfile
import tomllib
import sys

import yaml
import replay as r

WORKFLOW = ".github/workflows/ci-publication-verify.yml"
ACTION = ".github/actions/lean-cache-release-seed/action.yml"
FIELDS = {"elan_key", *(f"{layer}_{field}" for layer in ("dependency", "project")
                         for field in ("key", "archive_path", "restore_prefix"))}


def steps(data):
    return yaml.safe_load(data)["jobs"]["cache"]["steps"]


def reader(repository, revision):
    return next(step for step in steps(r.show(repository, revision, WORKFLOW)) if step.get("id") == "keys")


def run_suite(repository, cfg, out, assets, shared, old_tools):
    if shared:
        original_asset = r.asset

        def lookup(folder, name, digest, url):
            candidate = shared / name
            if candidate.is_file():
                assert r.sha(candidate.read_bytes()) == digest
                return candidate
            return original_asset(folder, name, digest, url)

        r.asset = lookup
    out.mkdir()
    assets.mkdir(exist_ok=True)
    rows = {}
    with tempfile.TemporaryDirectory(dir=out, prefix="checkouts-") as temp:
        scratch = Path(temp)
        roots = {}
        for label in ("base", "head", "rollback", "historical"):
            revision = cfg[label]
            root = scratch / (label + " checkout")
            r.make_checkout(repository, root, revision,
                            (WORKFLOW, ACTION, r.PROFILE, r.INSTALLER, r.AGGREGATE,
                             r.MANIFEST, r.FILEMAP, r.LAKE, r.TOOLCHAIN))
            roots[label] = root
            if label == "historical":
                pin = json.loads((root / r.AGGREGATE).read_bytes())["sha256"]
                if old_tools:
                    (root / "tools").symlink_to(old_tools, target_is_directory=True)
                else:
                    archive = r.archive(repository, revision, assets)
                    log = r.command(sys.executable, root / r.INSTALLER, "--archive", archive,
                                    env=r.inputs_env(root, scratch))
                    (out / "historical-install.log").write_bytes(log)
                assert (root / "tools/.release-sha256").read_text().strip() == pin
                assert (root / r.LEGACY).is_file()
            else:
                r.archive_only(repository, root, revision, assets, r.inputs_env(root, scratch))
        head = roots["head"]
        assert r.sha((head / r.PROFILE).read_bytes()) == cfg["profile_sha256"]
        profile = tomllib.loads((head / r.PROFILE).read_text())["tools"]
        system, arch = r.host_platform()
        platform = {"darwin": "macos", "linux": "linux"}[system] + "-" + arch
        pins = {}
        for component in r.TOOLS:
            config = profile["http:" + component]
            pin = config["platforms"][platform]
            pins[component] = pin["checksum"].removeprefix("sha256:")
            if shared:
                url = pin["url"].split("?")[0]
                asset = r.asset(assets, url.rsplit("/", 1)[-1], pins[component], url)
                target = scratch / "mise-data/installs" / ("http-" + component) / config["version"] / component
                target.parent.mkdir(parents=True)
                target.symlink_to(asset)
        live = {key: os.environ[key] for key in r.EVENTS["dispatch"] if key in os.environ}
        events = r.EVENTS | ({"live": live} if len(live) == 3 else {})

        def execute(source, case, expect=0, step_source=None, event=None, env_override=None):
            root = roots[source]
            selected = source if step_source is None else step_source
            step = reader(repository, cfg[selected])
            env = r.inputs_env(root, scratch) | r.tested_env({}, case)
            env.update(events.get(case, {}) if event is None else event)
            env.update({key: value.replace("${{ github.workspace }}", str(root))
                        for key, value in step.get("env", {}).items()})
            env.update(GITHUB_SHA=cfg[source])
            env.update(env_override or {})
            row = r.execute(out, source + "-" + case, step["run"].rstrip(), root, env, expect, FIELDS)
            row.update(checkout=cfg[source], workflow=cfg[selected], profile=(root / r.PROFILE).is_file(),
                       legacy=(root / r.LEGACY).is_file(), identity={key: env[key] for key in r.EVENTS["dispatch"]})
            rows[source + "-" + case] = row
            return row["values"]

        for case in (*r.VALID, *events, *r.INVALID):
            expect = 2 if case in r.INVALID else 0
            values = []
            for label in ("base", "head", "rollback"):
                with r.mutate(roots[label], case):
                    values.append(execute(label, case, expect))
            assert values[0] == values[1] == values[2], (case, values)
            if not expect:
                event = rows["head-" + case]["identity"]
                suffix = event["GITHUB_RUN_ID"] + "-" + event["GITHUB_RUN_ATTEMPT"]
                for layer in ("dependency", "project"):
                    assert values[1][layer + "_key"] == values[1][layer + "_restore_prefix"] + suffix
        historic = execute("historical", "original")
        assert historic and not (roots["historical"] / r.PROFILE).exists()
        execute("historical", "forced-candidate", 1, step_source="head")
        before = rows["head-registered"]["values"]
        (head / "tools").rename(head / "parked-tools")
        (head / r.AGGREGATE).unlink()
        assert execute("head", "no-aggregate") == before
        (head / r.PROFILE).rename(head / "parked-profile.toml")
        execute("head", "missing-profile", 1)
        (head / "parked-profile.toml").rename(head / r.PROFILE)
        original = (head / r.PROFILE).read_bytes()
        tag = b"0.1.0-alpha.8.pr.166"
        assert tag in original
        # A cold store with the reader asset unavailable.
        blocked = re.sub(rb"https://[^\"\n]+/trureturing-dependency-cache-[^\"\n]+", b"http://127.0.0.1:1/unavailable", original)
        assert blocked != original
        (head / r.PROFILE).write_bytes(blocked)
        execute("head", "missing-reader", 1, env_override={"MISE_DATA_DIR": str(scratch / "missing-data"),
                                                                    "MISE_CACHE_DIR": str(scratch / "missing-cache")})
        (head / r.PROFILE).write_bytes(original)
        for component, digest in pins.items():
            env = r.inputs_env(head, scratch) | {"MISE_ACTIVATE_AGGRESSIVE": "1"}
            path = Path(r.command("mise", "-C", head / Path(r.PROFILE).parent, "which", component,
                                  "--tool", "http:" + component, env=env).decode().strip())
            assert r.sha(path.read_bytes()) == digest

    r.save(out / "results.json", dict(candidate=cfg, system=system, arch=arch, pins=pins, rows=rows))
    print(f"{len(rows)} reader executions on {system}/{arch}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("config", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--assets", type=Path, required=True)
    parser.add_argument("--shared", type=Path)
    parser.add_argument("--old-tools", type=Path)
    opts = parser.parse_args()
    run_suite(opts.repository.resolve(), json.loads(opts.config.read_bytes()), opts.output.resolve(),
              opts.assets.resolve(), opts.shared and opts.shared.resolve(), opts.old_tools and opts.old_tools.resolve())
