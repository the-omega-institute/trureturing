"""Replay the issued manifest inputs through the guide on a genuine retired checkout."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import io
import json
import os
import platform
import re
import subprocess
import tempfile
import tomllib

PROFILE = "Meta/manifest-route/mise.toml"
GUIDE = "agents/CONTEXT.md"
PREVIOUS = "Meta/current-admission/mise.toml"
TOOL = "http:trureturing-admission"
BINARY = "trureturing-admission"
COMMAND = 'mise --quiet -C Meta/manifest-route exec http:trureturing-admission -- /usr/bin/env -C "$PWD" trureturing-admission route <manifest>'
RUNNERS = {("Linux", "aarch64"): ("ubuntu-24.04-arm", "linux-arm64"),
           ("Darwin", "arm64"): ("macos-26", "macos-arm64")}
ABSENT = ("Meta/tools-release.json", "tools", "build/tools-releases")
SUBSET = {"formal-file-existing", "formal-stdin", "formal-real-overfull", "formal-real-recovery", "formal-stdin-selector"}
FIELDS = ("input", "stdout", "stderr")


def digest(raw):
    return sha256(raw).hexdigest()


def archive_for(reference, runner):
    record = reference["platforms"][runner]
    url = f"repos/the-omega-institute/trureturing/actions/artifacts/{record['artifact']}/zip"
    raw = subprocess.check_output(["gh", "api", "--allow-escape-sequences", url])
    assert "sha256:" + digest(raw) == record["digest"]
    return ZipFile(io.BytesIO(raw))


def data_at(archive, summary, label, phase, name, stream):
    raw = archive.read(f"{label}/{phase}/{name}.{stream}")
    assert digest(raw) == summary["observed"][label]["phases"][phase][name][stream + "_sha256"]
    return raw


def stderr_at(raw, name, root):
    if name != "missing-file":
        return raw
    prefix = b"INFRASTRUCTURE_FAILURE Could not find file '"
    tail = b"/build/route-inputs/missing-file.manifest'.\n"
    assert raw.startswith(prefix + b"/") and raw.endswith(tail) and raw.count(b"\n") == 1
    return prefix + os.fsencode(root) + tail


def arguments(name, mode):
    assert re.fullmatch("[a-z0-9-]+", name)
    path = "build/route-inputs/" + name + ".manifest"
    return {"file": [path], "yaml": [path], "missing": [path], "stdin": ["-"], "absolute": ["/route-evidence.manifest"],
            "none": [], "extra": ["-", "-"]}[mode]


def cases(summary):
    phases = summary["observed"]["host"]["phases"]
    assert set(phases["documented-old"]) == SUBSET and set(phases["documented-native"]) == SUBSET
    assert len(phases["cold"]) == 28 and set(phases["rollback"]) == set(phases["restored"]) == SUBSET
    return {phase: phases[phase] for phase in ("cold", "rollback", "restored")}


def rollback_profile(reference, fallback, summary, platform_key):
    issued = summary["observed"]["host"]["isolation"]
    expected = issued["before"][PREVIOUS]
    assert expected == issued["during"][PROFILE]
    previous = fallback
    if "historical_rollback" in reference:
        source = reference["historical_rollback"]
        assert source["host"] == reference["ordinary_head"] and source["path"] == PREVIOUS
        previous = source["profile"].encode()
        assert source["sha256"] == expected
    assert digest(previous) == expected
    selected = tomllib.loads(previous.decode())["tools"][TOOL]["platforms"][platform_key]
    assert selected["url"] == issued["rollback"]["url"] and selected["checksum"] == "sha256:" + issued["rollback"]["archive_sha256"]
    return previous


def verify_evidence(payload, output, reference):
    runner, _ = RUNNERS[(payload["system"], payload["arch"])]
    assert payload["revision"] == reference["retired"] and payload["inputs"] == reference["inputs"]
    assert payload["source"] == reference["platforms"][runner]
    assert payload["absent"] == list(ABSENT) and payload["command"] == COMMAND
    assert payload["binaries"]["cold"] == payload["binaries"]["restored"] == payload["source"]["native"]["binary_sha256"]
    assert payload["binaries"]["rollback"] != payload["binaries"]["cold"]
    assert payload["changed_profiles"] == {"cold": [], "rollback": [PROFILE], "restored": []}
    with archive_for(reference, runner) as archive:
        summary = json.loads(archive.read("result.json"))
        assert summary["revision"] == reference["ordinary_head"] and summary["controller"] == payload["source"]["head"]
        assert summary["run_id"] == str(payload["source"]["run"]) and summary["release"] == reference["release"]
        assert payload["binaries"]["rollback"] == summary["observed"]["host"]["isolation"]["rollback"]["binary_sha256"]
        expected_cases = cases(summary)
        assert payload["records"].keys() == expected_cases.keys()
        for phase, rows in expected_cases.items():
            assert payload["records"][phase].keys() == rows.keys()
            for name, case in rows.items():
                result = payload["records"][phase][name]
                assert result["exit"] == case["exit"] and result["arguments"] == arguments(name, case["input_mode"])
                for stream in FIELDS:
                    expect = data_at(archive, summary, "host", phase, name, stream)
                    if stream == "stderr":
                        expect = stderr_at(expect, name, payload["checkout"])
                    actual = (output / phase / f"{name}.{stream}").read_bytes()
                    assert actual == expect and digest(actual) == result[stream], (phase, name, stream)
                    if phase == "rollback":
                        continue
                    for label in ("155", "226", "229"):
                        original_phase = "documented-old" if phase == "restored" else "old"
                        original = summary["observed"][label]["phases"][original_phase][name]
                        assert result["exit"] == original["exit"]
                        content = data_at(archive, summary, label, original_phase, name, stream)
                        if stream == "stderr":
                            content = stderr_at(content, name, payload["checkout"])
                        assert actual == content, (label, phase, name, stream)
    return payload


def qualify_checkout(root, output, reference):
    root, output = Path(root).resolve(), Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    original = (root / PROFILE).read_bytes()
    previous = (root / PREVIOUS).read_bytes()
    revision = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True).strip()
    assert revision == reference["retired"] and all(not (root / path).exists() for path in ABSENT)
    material = {path: digest((root / path).read_bytes()) for path in reference["inputs"]}
    assert material == reference["inputs"]
    assert (root / GUIDE).read_text().split("`").count(COMMAND) == 1
    system, arch = platform.system(), platform.machine()
    runner, platform_key = RUNNERS[(system, arch)]
    source = reference["platforms"][runner]
    result = {"revision": revision, "inputs": material, "system": system, "arch": arch, "source": source,
              "checkout": str(root), "absent": list(ABSENT), "command": COMMAND, "records": {}, "binaries": {}, "changed_profiles": {}}
    with archive_for(reference, runner) as archive, tempfile.TemporaryDirectory(dir=output.parent) as scratch:
        summary = json.loads(archive.read("result.json"))
        expected = cases(summary)
        previous = rollback_profile(reference, previous, summary, platform_key)
        config_root = Path(PROFILE).parent
        tmp = Path(scratch)
        try:
            for phase, rows in expected.items():
                selection = previous if phase == "rollback" else original
                if (root / PROFILE).read_bytes() != selection:
                    (root / PROFILE).write_bytes(selection)
                identity = tomllib.loads(selection.decode())["tools"][TOOL]["platforms"][platform_key]
                expected_binary = summary["observed"]["host"]["isolation"]["rollback"] if phase == "rollback" else source["native"]
                assert identity["checksum"] == "sha256:" + expected_binary["archive_sha256"]
                env = os.environ | {"MISE_YES": "1", "MISE_TRUSTED_CONFIG_PATHS": str(root),
                                    "MISE_CEILING_PATHS": str(root.parent)}
                for name in ("DATA", "CACHE", "STATE", "CONFIG"):
                    env[f"MISE_{name}_DIR"] = str(tmp / phase / name.lower())
                mise = ["mise", "--quiet", "-C", str(config_root)]
                subprocess.run(mise + ["install", TOOL], cwd=root, env=env, check=True, timeout=240)
                path = Path(os.fsdecode(subprocess.check_output(mise + ["which", BINARY], cwd=root, env=env)).strip()).resolve()
                assert path.is_relative_to(tmp) and digest(path.read_bytes()) == expected_binary["binary_sha256"]
                result["binaries"][phase] = expected_binary["binary_sha256"]
                dest = output / phase
                dest.mkdir()
                result["records"][phase] = {}
                for name, case in rows.items():
                    data = data_at(archive, summary, "host", phase, name, "input")
                    mode = case["input_mode"]
                    args = arguments(name, mode)
                    if mode in ("file", "yaml"):
                        fixture = root / args[0]
                        fixture.parent.mkdir(parents=True, exist_ok=True)
                        fixture.write_bytes(data)
                    if mode == "missing":
                        assert not (root / args[0]).exists()
                    shell = 'exec ' + COMMAND.removesuffix(' <manifest>') + ' "$@"'
                    proc = subprocess.run(["bash", "-c", shell, "documented-route", *args], cwd=root, env=env,
                                          capture_output=True, input=data if mode == "stdin" else b"", timeout=120)
                    row = {"exit": proc.returncode, "arguments": args}
                    for key, contents in (("input", data), ("stdout", proc.stdout), ("stderr", proc.stderr)):
                        (dest / f"{name}.{key}").write_bytes(contents)
                        row[key] = digest(contents)
                    result["records"][phase][name] = row
                changes = subprocess.check_output([
                    "git", "-C", root, "diff", "--name-only", "HEAD", "--", ":(glob)**/mise.toml",
                    ":(glob).config/mise/**/*.toml", ":(literal)mise.toml",
                ], text=True).splitlines()
                assert changes == ([PROFILE] if phase == "rollback" else []), (phase, changes)
                result["changed_profiles"][phase] = changes
        finally:
            if (root / PROFILE).read_bytes() != original:
                (root / PROFILE).write_bytes(original)
    assert all(not (root / p).exists() for p in ABSENT)
    assert all(digest((root / p).read_bytes()) == value for p, value in material.items())
    verify_evidence(result, output, reference)
    (output / "manifest-route-verified.json").write_text(json.dumps(result, indent=2) + "\n")
    return result
