"""Reproduce the files emitted from pinned Inspector inputs after the public command."""
import importlib.util
import json
import os
from pathlib import Path
import platform
import py_compile
import re
import shutil
import subprocess
import tempfile
import tomllib

from provenance import sha

REG_PIN = ".config/mise/conf.d/reg-workspace.toml"
PROJECTS = ("lean-inspector", "lean-inspector-reg", "lean-inspector-interface")


def verify(result):
    remaining = set(result["unattributed_files"])
    if not remaining:
        return
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as temp:
        scratch = Path(temp)
        owned = {}
        paths = {f"tools/{name}/.lake/package-overrides.json" for name in PROJECTS}
        if remaining & paths:
            settings = tomllib.loads(Path(REG_PIN).read_text())["tools"]["http:trureturing-reg-workspace"]
            arch = {"Darwin": "macos-arm64", "Linux": "linux-arm64"}[platform.system()]
            asset = settings["platforms"][arch]
            executable = Path(os.environ["MISE_DATA_DIR"]) / "installs/http-trureturing-reg-workspace" / settings["version"] / "trureturing-reg-workspace"
            assert "sha256:" + sha(executable) == asset["checksum"]
            expected = scratch / "reg-tools"
            manifests = {}
            for project in PROJECTS:
                name = f"tools/{project}/lake-manifest.json"
                assert name in result["verified_files"], name
                target = expected / project / "lake-manifest.json"
                target.parent.mkdir(parents=True)
                shutil.copyfile(name, target)
                manifests[name] = sha(target)
            response = subprocess.check_output([executable, "prepare", Path.cwd(), expected], cwd=scratch)
            for path in paths & remaining:
                rebuilt = expected / Path(path).relative_to("tools")
                assert sha(rebuilt) == result["files"][path], path
                owned[path] = dict(generator="reg-workspace", profile=REG_PIN, executable=sha(executable),
                                   manifests=manifests, selection=json.loads(response), reproduced=sha(rebuilt))

        config = Path("tools/lean-inspector-reg/.lake/config")
        lake = [name for name in remaining if re.fullmatch(re.escape(str(config)) + r"/[0-9]+/lakefile\.olean(?:\.trace)?", name)]
        if lake:
            # Lake uses these absolute paths when it compiles configuration. Preserve the
            # original directory and reconstruct it in the same location from the installed inputs.
            previous = scratch / "original-config"
            config.rename(previous)
            try:
                overrides = config.parent / "package-overrides.json"
                process = subprocess.run(["lake", "-d", str(config.parents[1]), "--packages=" + str(overrides.resolve()),
                                          "env", "true"], capture_output=True, timeout=600)
                if process.returncode:
                    raise ValueError(process.stderr.decode(errors="replace")[-1800:])
                lean_hash = subprocess.check_output(["lean", "--githash"], text=True).strip()
                for name in lake:
                    file = Path(name)
                    trace = file if file.suffix == ".trace" else Path(name + ".trace")
                    data = json.loads(trace.read_bytes())
                    assert data["idx"] == int(file.parent.name) and data["leanHash"] == lean_hash
                    assert sha(file) == result["files"][name], name
                    owned[name] = dict(generator="lake", trace=data, reproduced=sha(file))
            finally:
                if config.is_dir():
                    shutil.rmtree(config)
                previous.rename(config)

        for name in remaining:
            if "/__pycache__/" not in name or not name.endswith(".pyc"):
                continue
            source = Path(importlib.util.source_from_cache(name))
            assert str(source) in result["verified_files"], source
            target = scratch / "expected.pyc"
            flags = int.from_bytes(Path(name).read_bytes()[4:8], "little")
            mode = {0: py_compile.PycInvalidationMode.TIMESTAMP, 1: py_compile.PycInvalidationMode.UNCHECKED_HASH,
                    3: py_compile.PycInvalidationMode.CHECKED_HASH}[flags]
            py_compile.compile(str(source.resolve()), cfile=str(target), doraise=True, invalidation_mode=mode)
            assert sha(target) == result["files"][name], name
            owned[name] = dict(generator="python", source=str(source), reproduced=sha(target))
        result["verified_files"].update(owned)
        result["unattributed_files"] = sorted(remaining - owned.keys())
