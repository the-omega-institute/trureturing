"""Capture retired-host caller material and verify it against pinned public releases."""
from pathlib import Path
import importlib._bootstrap_external as bytecode
import importlib.util
import platform
import shutil
import sys
import tempfile
import tomllib
import json
import os
import runpy
import subprocess

fixture = Path(__file__).resolve().parent
rules = runpy.run_path(str(fixture / "provenance.py"))


def begin(root, out):
    events = out / "aggregate-events.jsonl"
    events.touch(exist_ok=False)
    watcher = subprocess.Popen(["node", fixture / "watch.cjs", root, events],
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    if watcher.stdout.readline() != b"ready\n":
        raise RuntimeError("aggregate file event subscription failed")
    return watcher


def generated_materials(provenance):
    files = provenance["files"]
    verified = provenance["verified_files"]
    derived = {}
    for name in provenance["unattributed_files"]:
        path = Path(name)
        if path.suffix != ".pyc" or path.parent.name != "__pycache__":
            continue
        try:
            source = Path(importlib.util.source_from_cache(name))
            expected_name = importlib.util.cache_from_source(str(source))
        except ValueError:
            continue
        if expected_name != name or str(source) not in verified:
            continue
        raw = source.read_bytes()
        if rules["sha"](source) != files[str(source)]:
            continue
        absolute = str(source.absolute())
        code = bytecode.SourceFileLoader(str(source), absolute).source_to_code(raw, absolute)
        candidates = [
            bytecode._code_to_timestamp_pyc(code, int(source.stat().st_mtime), len(raw)),
            bytecode._code_to_hash_pyc(code, importlib.util.source_hash(raw), True),
            bytecode._code_to_hash_pyc(code, importlib.util.source_hash(raw), False),
        ]
        if any(path.read_bytes() == content for content in candidates):
            derived[name] = {"source": str(source), "source_sha256": files[str(source)],
                             "producer": verified[str(source)], "python": sys.version.split()[0],
                             "sha256": files[name], "kind": "cpython-bytecode"}

    workspaces = ("lean-inspector", "lean-inspector-interface", "lean-inspector-reg")
    outputs = [Path("tools", name, ".lake/package-overrides.json") for name in workspaces]
    required = [Path("tools", name, "lake-manifest.json") for name in workspaces]
    if (any(str(path) in provenance["unattributed_files"] for path in outputs)
            and all(str(path) in verified for path in required)):
        profile = Path(".config/mise/conf.d/reg-workspace.toml")
        config = tomllib.loads(profile.read_text())["tools"]["http:trureturing-reg-workspace"]
        arch = {("Darwin","arm64"):"macos-arm64", ("Linux","aarch64"):"linux-arm64",
                ("Linux","x86_64"):"linux-x64"}[(platform.system(),platform.machine())]
        pin = config["platforms"][arch]
        environment = dict(os.environ, MISE_CONFIG_FILE=str(profile.absolute()), MISE_ACTIVATE_AGGRESSIVE="1")
        binary = Path(subprocess.check_output(["mise","-q","-C",str(profile.parent),"exec",
                    "http:trureturing-reg-workspace","--","/usr/bin/which","trureturing-reg-workspace"],
                    text=True,env=environment).strip()).resolve(strict=True)
        if "sha256:"+rules["sha"](binary) != pin["checksum"]:
            raise ValueError("Reg workspace executable differs from the registered hash")
        with tempfile.TemporaryDirectory(prefix="omega-reg-override-proof-") as temporary:
            repository = Path(temporary)
            host_inputs = [Path(name) for name in ("lake-manifest.json","Reg/lake-manifest.json",
                          "Reg/lakefile.toml",".config/mise/conf.d/reg-interface.toml")]
            for rel in [*host_inputs, *required]:
                target = repository/rel
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(rel,target)
            for operation in ("prepare","check"):
                subprocess.run([binary,operation,repository],check=True,stdout=subprocess.DEVNULL)
            for rel in outputs:
                label = str(rel)
                if label in files and rules["sha"](repository/rel) == files[label] == rules["sha"](rel):
                    derived[label] = {"kind":"reg-workspace-override","profile":str(profile),
                                      "version":config["version"],"binary_sha256":pin["checksum"],"sha256":files[label]}
    for name, receipt in derived.items():
        verified[name] = receipt
    provenance["unattributed_files"] = sorted(set(files)-verified.keys())
    return derived


def finish(watcher, out, known_digests):
    watcher.stdin.close()
    if watcher.wait(timeout=15) != 0:
        raise RuntimeError("aggregate file event subscription failed")
    events = [json.loads(line) for line in (out / "aggregate-events.jsonl").read_text().splitlines()]
    cache = Path("build/tools-releases")
    final = {"tools":Path("tools").is_dir(),"lock":Path("Meta/tools-release.json").is_file(),
             "stamp":Path("tools/.release-sha256").is_file(),"archives":{p.name:rules["sha"](p) for p in cache.glob("*.tar.gz")}}
    provenance = rules["attribution"](Path("tools"),rules["archive_observations"](events,final["archives"]))
    generated = generated_materials(provenance)
    commands = {}
    for log in sorted(list(out.glob("*.stdout")) + list(out.glob("*.stderr"))):
        with log.open("rb") as stream:
            indicators=[line.decode(errors="replace").strip() for line in stream if rules["AGGREGATE_LOG"].search(line)]
        commands[log.name]={"aggregate_indicators":indicators}
    row = {"events":events,"final":final,"commands":commands,"provenance":provenance,"reproductions":generated}
    problems = []
    def check(ok, detail):
        if not ok:
            problems.append(detail)
    origins = rules["check_active_materials"](row,"omega-consumer",set(known_digests),check)
    (out/"material-provenance.json").write_text(json.dumps({"rows":row,"summary":origins,"failures":problems},indent=2)+"\n")
    return problems
