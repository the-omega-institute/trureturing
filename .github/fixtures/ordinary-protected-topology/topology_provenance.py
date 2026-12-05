"""Authenticate aggregate-free checkout material at its exact declared paths."""
from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import platform
import re
import stat
import subprocess
import tarfile
import tempfile
import tomllib
from urllib.parse import urlparse

PIN = "Meta/tools-release.json"
CACHE = "build/tools-releases"
RUNTIME = "http:trureturing-compiled-judge-runtime"
REG = "http:trureturing-reg-workspace"
RUNTIME_PROFILES = (
    "Meta/report-prepare-workspace/mise.toml", "Meta/scoped-report-workspace/mise.toml",
    "Meta/local-gate/mise.toml", ".config/mise/conf.d/compiled-judge-runtime.toml",
)
REG_PROFILE = ".config/mise/conf.d/reg-workspace.toml"
REG_PATHS = tuple(f"tools/{name}/lake-manifest.json" for name in
                  ("lean-inspector", "lean-inspector-reg", "lean-inspector-interface"))
LAKE_TRACE = re.compile(r"tools/lean-inspector-reg/\.lake/config/([0-9]+)/lakefile\.olean(\.trace)?")
AGGREGATE = re.compile(r'trureturing-tools/releases/download/|Installed tools v|\.github/scripts/install-tools\.py')
HEX = re.compile(r"[0-9a-f]{64}")


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def regular(path):
    return stat.S_ISREG(path.lstat().st_mode)


def pinned(profile, tool):
    data = tomllib.loads(profile.read_text())["tools"][tool]
    key = {"Darwin": "macos", "Linux": "linux"}[platform.system()] + "-arm64"
    return data.get("platforms", {}).get(key, data)


def get_archive(spec, root):
    expected = spec["checksum"].removeprefix("sha256:")
    url = urlparse(spec["url"])
    require(HEX.fullmatch(expected) and url.scheme == "https" and url.hostname == "github.com"
            and re.fullmatch(r"/the-omega-institute/(?!trureturing-tools/)[^/]+/releases/download/[^/]+/[^/]+", url.path)
            and not url.query and not url.fragment, f"invalid release pin {spec}")
    dst = root / expected
    if not os.path.lexists(dst):
        with tempfile.NamedTemporaryFile(dir=root) as partial:
            subprocess.run(["curl","--silent","--show-error","--fail","--location","--max-time","120",
                            "--max-filesize","200000000","--output",partial.name,spec["url"]], check=True)
            require(sha(Path(partial.name)) == expected, f"checksum mismatch {spec['url']}")
            os.link(partial.name,dst)
    require(regular(dst) and sha(dst) == expected, f"corrupt archived release {dst}")
    return dst


def released_paths(archive):
    with tarfile.open(archive, "r:gz") as bundle:
        members = {}
        for m in bundle:
            name = m.name.removeprefix("./")
            require(not PurePosixPath(name).is_absolute() and ".." not in PurePosixPath(name).parts,
                    f"unsafe package member {m.name}")
            if m.isfile():
                require(name not in members, f"duplicate package member {name}")
                members[name] = m
        declared = set()
        for manifest in ("runtime-files.txt", "frozen-inputs.txt"):
            if manifest in members:
                text = bundle.extractfile(members[manifest]).read().decode().splitlines()
                declared.update(line for line in text if line.startswith("tools/"))
        require(declared <= members.keys(), "release manifest references an absent or nonregular path")
        return {name: (hashlib.file_digest(bundle.extractfile(members[name]),"sha256").hexdigest(),
                       bool(members[name].mode & 0o111)) for name in declared}


def regenerate_overrides(host, workspace, archive, env, profile_host):
    expectation = workspace / "tools"
    with tarfile.open(archive, "r:gz") as bundle:
        for member in bundle:
            name = member.name.removeprefix("./")
            if name in REG_PATHS:
                dst = workspace/name
                dst.parent.mkdir(parents=True, exist_ok=True)
                require(member.isfile() and not dst.exists(), f"invalid Lake manifest {member.name}")
                dst.write_bytes(bundle.extractfile(member).read())
    reg = get_archive(pinned(profile_host/REG_PROFILE,REG), workspace.parent)
    exe = workspace/"reg-workspace"
    exe.write_bytes(reg.read_bytes())
    exe.chmod(0o700)
    subprocess.run([exe,"prepare",host,expectation],cwd=workspace,env=env,check=True,capture_output=True)
    return {name.replace("lake-manifest.json",".lake/package-overrides.json"):
            sha(workspace / name.replace("lake-manifest.json",".lake/package-overrides.json"))
            for name in REG_PATHS}


def audit_tools(tools, packages, overrides, lean_hash, arch):
    if not os.path.lexists(tools):
        return {}
    require(stat.S_ISDIR(tools.lstat().st_mode), "tools must be a directory")
    files, dirs = {}, set()
    for path in tools.rglob("*"):
        name = "tools/" + path.relative_to(tools).as_posix()
        mode = path.lstat().st_mode
        if stat.S_ISDIR(mode):
            dirs.add(name)
            continue
        require(stat.S_ISREG(mode), f"unexplained nonregular tool material {name}")
        require(not name.endswith(("/.release-sha256",".tar.gz")), f"aggregate material {name}")
        files[name] = (sha(path), bool(mode & 0o111))
    require(files, "empty unexplained tools directory")
    matches = {origin: entries for origin, entries in packages.items()
               if entries and entries.keys() <= files.keys() and
               all(files[name] == item for name,item in entries.items())}
    require(matches, "tools do not match a complete profile-pinned component")
    owned = set().union(*(entries.keys() for entries in matches.values()))
    extra = files.keys() - owned
    for name in extra & overrides.keys():
        require(files[name] == (overrides[name], False), f"corrupt generated Lake override {name}")
    lake = extra - overrides.keys()
    for name in lake:
        match = LAKE_TRACE.fullmatch(name)
        require(match, f"unexplained material {name}")
        path = tools / name.removeprefix("tools/")
        if match[2]:
            trace = json.loads(path.read_bytes())
            require(name.removesuffix(".trace") in lake and trace["idx"] == int(match[1])
                    and trace["leanHash"] == lean_hash and trace["platform"].startswith(arch)
                    and re.fullmatch("[0-9a-f]{16}", trace["configHash"]),
                    f"Lake config trace does not match the actual toolchain {name}")
        else:
            with path.open("rb") as stream:
                header = stream.read(5)
            require(name + ".trace" in lake and header == b"olean", f"corrupt Lake config object {name}")
    require(dirs <= {str(parent) for name in files for parent in PurePosixPath(name).parents},
            "unexplained empty tool directory")
    return {"components": sorted(matches), "declared": len(owned), "generated_reg": sorted(extra - lake),
            "lake_config": sorted(lake), "material_sha256": {name:item[0] for name,item in sorted(files.items())}}


def attribute_archives(profile_host, cache, events):
    observed = {}
    lock_present = False
    if os.path.lexists(cache):
        require(stat.S_ISDIR(cache.lstat().st_mode), "archive cache must be a real directory")
        for material in cache.iterdir():
            require(regular(material), f"irregular cache material {material.name}")
            if material.name == "install.lock":
                require(material.stat().st_size == 0, "corrupt installer lock")
                lock_present = True
            else:
                require(material.name.endswith(".tar.gz"), f"unexplained cache material {material.name}")
                observed[material.name] = sha(material)
    archived = {}
    latest = {}
    for event in events:
        folder, name = event["folder"],event["entry"]
        require((folder,name) not in {("Meta","tools-release.json"),("tools",".release-sha256")},
                f"aggregate path activity {(folder,name)}")
        if folder == CACHE and name.endswith(".tar.gz"):
            if event.get("sha256"):
                latest[name] = event["sha256"]
            elif event.get("missing"):
                require(name in latest, f"archive observed without digest {name}")
                archived[(name,latest.pop(name))] = None
    for name,digest in (latest | observed).items():
        archived[(name,digest)] = None
    if not archived:
        return lock_present, {}
    profiles = {
        **{name: (RUNTIME,) for name in RUNTIME_PROFILES},
        REG_PROFILE: (REG,),
        "Meta/current-admission/mise.toml": ("http:trureturing-admission",),
        "Meta/filemap-producer/mise.toml": ("http:trureturing-ci-check", "http:trureturing-scribe-filemap"),
    }
    profiles[RUNTIME_PROFILES[2]] += ("http:trureturing-ci-check","http:trureturing-scribe-lean-inputs")
    known = {}
    for profile, tools in profiles.items():
        path = profile_host/profile
        if not path.is_file():
            continue
        settings = tomllib.loads(path.read_text())["tools"]
        for tool in tools:
            if tool in settings:
                pin = pinned(path,tool)
                if {"url","checksum"} <= pin.keys():
                    url = urlparse(pin["url"])
                    digest = pin["checksum"].removeprefix("sha256:")
                    if (url.scheme == "https" and url.hostname == "github.com" and
                            re.fullmatch(r"/the-omega-institute/(?!trureturing-tools/)[^/]+/releases/download/[^/]+/[^/]+",url.path)
                            and HEX.fullmatch(digest)):
                        for name in (Path(url.path).name, digest+".tar.gz"):
                            known.setdefault((name,digest), []).append(profile)
    for name,digest in archived:
        require((name,digest) in known, f"aggregate archive, corrupt or unexplained cache material {name}@{digest}")
    return lock_present, {name+"@"+digest:known[(name,digest)] for name,digest in sorted(archived)}


def audit(host, out, env, *, tools=None, cache=None, observed_events=None, profile_host=None):
    tools, cache = tools or host/"tools", cache or host/CACHE
    require(not os.path.lexists(host/PIN), "the aggregate lock is present")
    events_path = out/"materials.jsonl"
    events = [json.loads(row) for path in (events_path, observed_events) if path and path.exists()
              for row in path.read_bytes().splitlines()]
    lock_present, attributed_archives = attribute_archives(profile_host or host, cache, events)
    summary = dict(installer_lock=lock_present, archives=attributed_archives,
                   gate_watched=events_path.exists())
    for name in ("plan.stdout","plan.stderr","gate.stdout","gate.stderr"):
        require(not AGGREGATE.search((out/name).read_text(errors="replace")), f"aggregate installation in {name}")
    if not os.path.lexists(tools):
        return summary | {"tools": {}}
    archives = Path(env.get("TOPOLOGY_ARCHIVE_CACHE", out.parent/"verified-archives"))
    archives.mkdir(exist_ok=True)
    profile_host = profile_host or host
    available = {profile:get_archive(pinned(profile_host/profile,RUNTIME),archives)
                 for profile in RUNTIME_PROFILES if (profile_host/profile).is_file()}
    packages = {profile + "@" + archive.name:released_paths(archive) for profile,archive in available.items()}
    with tempfile.TemporaryDirectory(dir=archives) as temp:
        regeneration = Path(temp)
        overrides = regenerate_overrides(host,regeneration,available[RUNTIME_PROFILES[0]],env,profile_host)
    lean_version = subprocess.check_output(["lean","--version"],cwd=host,env=env,text=True)
    lean_hash, = re.findall(r"\b[0-9a-f]{40}\b",lean_version)
    arch = {"Darwin":"arm64-apple-darwin","Linux":"aarch64-unknown-linux"}[platform.system()]
    result = audit_tools(tools,packages,overrides,lean_hash,arch)
    return summary | {"tools":result}


def watch(host, out):
    file = out/"materials.jsonl"
    file.touch(exist_ok=False)
    process = subprocess.Popen(["node", Path(__file__).with_name("observe-materials.cjs"),host,file],
                               stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    require(process.stdout.readline() == b"ready\n", "material observer did not start")
    return process


def close_watch(process):
    process.stdin.close()
    require(process.wait(timeout=10) == 0, "material observer failed")


def authenticate_bindings(host, out, case, archives, inventory_sha, env):
    local = "Meta/local-gate/mise.toml"
    admission, scribe = "http:trureturing-admission", "http:trureturing-scribe-lean-inputs"
    profiles = {
        "TRURETURING_ADMISSION": ("Meta/current-admission/mise.toml", admission, "trureturing-admission"),
        "TRURETURING_SCRIBE_PROJECTION": (local, scribe, "bin/trureturing-scribe"),
        "TRURETURING_PROGRAM_WORKSPACE": (local, RUNTIME, "trureturing-compiled-judge-runtime"),
        "caller": (local, "http:trureturing-ci-check", "trureturing-ci-check"),
    }
    if case not in ("original", "without-project-inventory"):
        profiles["TRURETURING_ENGINEERING_PROJECT_FILES"] = (RUNTIME_PROFILES[-1], RUNTIME, "engineering-project-files.txt")
    receipt = json.loads((out / "bindings.json").read_bytes())
    require(receipt["exit"] == 0, "Make binding probe failed")
    for stream in ("stdout", "stderr"):
        require(sha(out / ("bindings." + stream)) == receipt[stream + "_sha256"], "binding stream differs")
    paths = json.loads((out / "bindings.stdout").read_bytes())
    require(paths == receipt["paths"], "binding paths differ from redirected stdout")
    aliases = {"TRURETURING_SOURCE_ADMISSION": "TRURETURING_ADMISSION"}
    if case != "original":
        aliases.update(TRURETURING_DELTA_ADMISSION="TRURETURING_ADMISSION",
                       TRURETURING_DELTA_SCRIBE_PROJECTION="TRURETURING_SCRIBE_PROJECTION")
    actual = {name for name, value in paths.items() if value is not None}
    require(actual == profiles.keys() | aliases.keys(), f"unexpected or missing host binding for {case}: {actual}")
    digests = receipt["file_sha256"]
    require(digests.keys() == actual, "missing bound-file digests")
    for alias, target in aliases.items():
        require(paths[alias] == paths[target] and digests[alias] == digests[target], f"alias mismatch {alias}")
    archives.mkdir(exist_ok=True)
    materials = {}
    for name, (profile, tool, relative) in profiles.items():
        selected = tomllib.loads((host / profile).read_text())["tools"][tool]
        path = Path(paths[name])
        suffix = PurePosixPath(tool.replace(":", "-"), selected["version"], relative).parts
        require(path.is_absolute() and path.parts[-len(suffix):] == suffix,
                f"{name} did not resolve to the selected profile version")
        if env.get("MISE_DATA_DIR"):
            require(path == Path(env["MISE_DATA_DIR"], "installs", *suffix), f"wrong mise installation for {name}")
        archive = get_archive(pinned(host / profile, tool), archives)
        with tarfile.open(archive, "r:gz") as bundle:
            members = [m for m in bundle if m.name.removeprefix("./") == relative or
                       (tool == scribe and PurePosixPath(m.name.removeprefix("./")).parts[1:] == PurePosixPath(relative).parts)]
            require(len(members) == 1 and members[0].isfile(), f"missing or irregular archive member for {name}")
            digest = hashlib.file_digest(bundle.extractfile(members[0]), "sha256").hexdigest()
        require(regular(path) and sha(path) == digest == digests[name], f"corrupt installed component {name}")
        if name == "TRURETURING_ENGINEERING_PROJECT_FILES":
            require(digest == inventory_sha, "bound inventory differs from the host registration")
        materials[name] = dict(profile=profile, version=selected["version"], archive=archive.name,
                               member=members[0].name, sha256=digest)
    return materials
