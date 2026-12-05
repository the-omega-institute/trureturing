"""Exercise the guide and build a real module with each selected runtime."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import tomllib

GUIDE = "skills/codex-formalize/SKILL.md"
PIN = Path("Meta/lean-build-workspace/mise.toml")
TOOL = "http:trureturing-compiled-judge-runtime"
INVENTORY = "trureturing-interface-inventory"
LOCK = Path("Meta/tools-release.json")
TARGET = "D5.S0.Carrier.Ring"
PRODUCT = Path(".lake/build/lib/lean/D5/S0/Carrier/Ring.olean")
CASES = ("candidate", "retired", "rollback", "restored")


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def block(guide, marker):
    snippet, = [text for text in re.findall(r"```sh\n(.*?)\n```", guide, re.S)
                if marker in text]
    return snippet


def replay(host, output, manifest):
    output.mkdir(parents=True)
    revisions = manifest["revisions"]
    env = os.environ | {
        "MISE_TRUSTED_CONFIG_PATHS": str(host),
        "MISE_CEILING_PATHS": str(host.parent),
        "MISE_DATA_DIR": str(output / "mise-data"),
        "MISE_CACHE_DIR": str(output / "mise-cache"),
        "MISE_STATE_DIR": str(output / "mise-state"),
        "STRATALINT_CACHE_WRITES": "false",
        "STRATALINT_ACCEPT_COLD_BUILD": "1",
        "PYTHONDONTWRITEBYTECODE": "1",
    }
    rows = {}
    evidence = dict(lane=manifest["lane"], revisions=revisions,
                    system=platform.system(), machine=platform.machine(), rows=rows)

    def save():
        part = output / "results.json.tmp"
        part.write_text(json.dumps(evidence, indent=2) + "\n")
        part.replace(output / "results.json")

    def call(*args, **kwargs):
        return subprocess.run(args, cwd=host, env=env | (kwargs.pop("extra", None) or {}),
                              capture_output=True, text=True, **kwargs)

    def checked(*args):
        return call(*args, check=True).stdout.strip()

    def record(row, key, args, expected=0, **kwargs):
        result = call(*args, **kwargs)
        row[key] = dict(exit=result.returncode, stdout=result.stdout, stderr=result.stderr)
        (output / f"{case}-{key}.log").write_text(result.stdout + result.stderr)
        save()
        if expected is not None and result.returncode != expected:
            raise RuntimeError(f"{case}/{key} exited {result.returncode} (expected {expected})\n"
                               + result.stdout + result.stderr)
        print(case, key, result.returncode, flush=True)
        return result

    def installed(directory, tool, extra=None):
        p = call("mise", "-q", "-C", directory, "which", "--tool", "http:" + tool,
                 tool, check=True, extra=extra)
        executable = Path(p.stdout.strip())
        assert executable.is_file() and os.access(executable, os.X_OK)
        return dict(sha256=digest(executable), format=checked("file", "-b", executable))

    def aggregate():
        return (host / "tools").exists() or any((host / "build/tools-releases").glob("*.tar.gz"))

    assert checked("git", "rev-parse", "--absolute-git-dir") != checked(
        "git", "rev-parse", "--path-format=absolute", "--git-common-dir")
    assert not aggregate()
    evidence["toolchain"] = checked("lean", "--version")
    evidence["sdk"] = checked("dotnet", "--version")
    evidence["mathlib"] = next(
        p["rev"] for p in read(host / "lake-manifest.json")["packages"] if p["name"] == "mathlib")
    for case in ("retired_base", *CASES):
        revision = revisions[case]
        checked("git", "switch", "--quiet", "--detach", revision)
        assert checked("git", "rev-parse", "HEAD") == revision
        assert checked("git", "status", "--porcelain") == ""
        guide = (host / GUIDE).read_text()
        row = rows[case] = {}
        if case == "retired_base":
            record(row, "old_setup", ("/bin/sh", "-ec", block(guide, "&& make -C tools dotnet")),
                   expected=2)
            assert "tools" in row["old_setup"]["stderr"]
            continue

        setup = guide[guide.index("From the selected linked worktree root"):guide.index("Before any deposit")]
        assert "make -C tools" not in setup
        setup_result = record(row, "setup", ("/bin/sh", "-ec", block(setup, "make formalization-setup")))
        assert setup_result.stdout.splitlines()[0] == revision
        assert not aggregate()
        pin = tomllib.loads((host / PIN).read_text())["tools"][TOOL]
        row["runtime"] = installed(PIN.parent, TOOL.removeprefix("http:")) | {"version": pin["version"]}
        reg = host / ".config/mise/conf.d"
        row["inventory"] = installed(reg, INVENTORY, {
            "MISE_OVERRIDE_CONFIG_FILENAMES": "reg-interface.toml",
            "MISE_CEILING_PATHS": str(reg.parent),
        })

        membership = block(guide, '"$reader" membership').replace("D5/path/Module.lean",
                                                                  "D5/S0/Carrier/Ring.lean")
        args = ("/bin/sh", "-ec", membership)
        query = record(row, "membership", args, expected=None)
        if query.returncode == 2 and (host / LOCK).is_file() and "build/tools-releases/" in query.stderr:
            row["membership_without_archive"] = row.pop("membership")
            archive = host / "build/tools-releases" / (read(host / LOCK)["sha256"] + ".tar.gz")
            try:
                record(row, "legacy_archive_cache", ("python3", "-I", "-B",
                    ".github/scripts/install-tools.py", "--cache-revision", revision))
                row["archive_sha256"] = digest(archive)
                assert row["archive_sha256"] == read(host / LOCK)["sha256"]
                record(row, "membership", args)
            finally:
                archive.unlink(missing_ok=True)
        assert row["membership"]["exit"] == 0

        capacity = block(guide, 'formalization-capacity "$lean_dir"')
        output_lines = record(row, "capacity", ("/bin/sh", "-ec", capacity),
                              extra={"lean_dir": "D5/S0/Carrier"}).stdout.splitlines()
        for directory, extension in (("D5/S0/Carrier", ".lean"), ("Blueprint/D5/S0/Carrier", ".scribe.cs")):
            count = len(list((host / directory).glob("*" + extension)))
            assert f"{directory} {count}" in output_lines, output_lines
        assert not aggregate()

        build = block(guide, 'make lean LEAN_TARGETS="D5.<dotted.module>"').replace("D5.<dotted.module>", TARGET)
        (host / PRODUCT).unlink(missing_ok=True)
        lean = record(row, "lean", ("/bin/sh", "-ec", build),
                      expected=None if case == "rollback" else 0)
        if lean.returncode == 0:
            assert re.search(r"\bBuilt " + re.escape(TARGET) + r"\b", lean.stdout + lean.stderr), lean.stdout
            record(row, "lake_no_build", ("lake", "--no-build", "build", TARGET))
            row["lean_product"] = digest(host / PRODUCT)
        else:
            assert not (host / PRODUCT).exists()
        # Older runtimes can materialize ignored judge inputs in tools/. The release archive
        # and its installation stamp are the aggregate installer evidence.
        assert not (host / "tools/.release-sha256").exists()
        assert not any((host / "build/tools-releases").glob("*.tar.gz"))
        assert checked("git", "status", "--porcelain") == ""
        if (host / "tools").exists():
            (host / "tools").rename(output / f"{case}-judge-inputs")
        save()

    for key in ("runtime", "inventory", "capacity", "lean_product"):
        assert rows["candidate"][key] == rows["retired"][key] == rows["restored"][key], key
    for key in ("inventory", "capacity"):
        assert rows["rollback"][key] == rows["retired"][key], key
    assert rows["rollback"]["runtime"]["sha256"] != rows["retired"]["runtime"]["sha256"]
    if "lean_product" in rows["rollback"]:
        assert rows["rollback"]["lean_product"] == rows["restored"]["lean_product"]
    evidence["complete"] = True
    save()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("host", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("manifest", type=Path)
    args = parser.parse_args()
    assert sys.version_info >= (3, 12), sys.version
    replay(args.host.resolve(), args.output.resolve(), read(args.manifest))
