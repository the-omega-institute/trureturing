"""Project the issued judge into the host Make entry and FILEMAP."""
import hashlib
import json
from pathlib import Path
import re
import tomllib

HERE = Path(__file__).resolve().parent
AREA = HERE.parent
PROFILE = "Meta/compiled-judge-test/mise.toml"
DRIVER_PIN = ".config/mise/conf.d/compiled-judge.toml"
OLD_RUNTIME_PIN = ".config/mise/conf.d/compiled-judge-runtime.toml"
LOCK = "Meta/tools-release.json"
GUIDE = "CLAUDE.md"
REGISTRY = "Meta/FILEMAP.toml"
DRIVER = "trureturing-compiled-judge"
RUNTIME = DRIVER + "-runtime"
PRODUCER = "the-omega-institute/trureturing-harness-lean"
PLATFORMS = {"linux-arm64": "linux-aarch64", "linux-x64": "linux-x86_64", "macos-arm64": "macos-aarch64"}
RUNNERS = {"ubuntu-24.04-arm": "linux-aarch64", "macos-26": "macos-aarch64"}
LANES = ("fixed", "ordinary")
MODES = ("installed", "cold")
AGGREGATE_INSTALLER = ".github/scripts/install-tools.py"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def save(path, data):
    path = Path(path)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    temporary.replace(path)


def replace_once(source, previous, selected):
    require(source.count(previous) == 1, f"expected one occurrence of {previous}")
    return source.replace(previous, selected, 1)


def checked_release(path):
    release = read(path)
    directory = Path(path).parent
    require(re.fullmatch(r"[0-9a-f]{40}", release["source"]), "invalid runtime source")
    version = release["version"]
    require(re.fullmatch(r"\d+\.\d+\.\d+-alpha\.\d+\.pr\.\d+", version)
            and version.endswith(f".pr.{release['pr']}") and release["pr"] > 257,
            "standalone requires a runtime release after #257")
    tag = "compiled-judge-runtime-v" + version
    require(release["tag"] == tag and release["url"] == f"https://github.com/{PRODUCER}/releases/tag/{tag}",
            "invalid standalone release URL")
    require(set(release["files"]) == set(PLATFORMS.values()), "incomplete platform release")
    for platform, row in release["files"].items():
        name = f"{RUNTIME}-{platform}.tar.gz"
        require(row["name"] == name and row["url"] == f"https://github.com/{PRODUCER}/releases/download/{tag}/{name}"
                and row["job"].startswith(f"https://github.com/{PRODUCER}/actions/runs/{release['run']}/job/")
                and re.fullmatch(r"sha256:[0-9a-f]{64}", row["zip_sha256"])
                and row["sha256"] == sha((directory / name).read_bytes()), f"wrong issued {platform} archive")
    for filename, url in (("compiled-lean-judge-runtime-result.json", release["build"]),
                          ("harness-check-result.json", release["registered_harness"])):
        event = read(directory / filename)
        require((event["head_sha"], event["run_attempt"], event["conclusion"], event["html_url"]) ==
                (release["source"], 1, "success", url), f"wrong completed producer event in {filename}")
    return release


def profile_bytes(release):
    table = f'tools."http:{RUNTIME}"'
    lines = [f"# Source {release['source']}", f"[{table}]", f'version = "{release["version"]}"',
             "strip_components = 0", 'bin_path = "."']
    for platform, archive in PLATFORMS.items():
        row = release["files"][archive]
        lines.extend(["", f"[{table}.platforms.{platform}]", f'url = "{row["url"]}"',
                      f'checksum = "sha256:{row["sha256"]}"'])
    return ("\n".join(lines) + "\n").encode()


def register(manifest, path, template):
    rows = manifest.splitlines(keepends=True)
    prefix = '  { pattern = "'
    entries = [(i, row.split('"')[1]) for i, row in enumerate(rows) if row.startswith(prefix)]
    require(path not in {name for _, name in entries}, f"already registered: {path}")
    index, = [i for i, name in entries if name == template]
    following = next(i for i, name in entries if name > path)
    rows.insert(following, rows[index].replace(f'"{template}"', f'"{path}"', 1))
    return "".join(rows)


ORIGINAL_RUNTIMES = {
    "a9431f63f2f4047ae81e99c26f31dc693830b05d1888c0734213d57f526144a6": "0.1.0-alpha.10.pr.168",
    "b7081142bdf369237e3985c8cb58a4017971c760d9890b626857ff38a5b2428e": "0.1.0-alpha.12.pr.257",
}


def change(source, release):
    require(tomllib.loads(source(DRIVER_PIN).decode())["tools"][f"http:{DRIVER}"]["version"]
            == "0.1.0-alpha.1.pr.112", "wrong original judge driver")
    require(sha(source(OLD_RUNTIME_PIN)) in ORIGINAL_RUNTIMES, "unrecognized original judge runtime pin")

    make = source("Makefile").decode()
    previous = f"""ifeq ($(wildcard {LOCK}),)
ifneq ($(and $(wildcard {DRIVER_PIN}),$(wildcard {OLD_RUNTIME_PIN})),)
compiled_judge_without_installer := compiled-judge-test
ifeq ($(value TRURETURING_COMPILED_JUDGE_RUNTIME),1)
ifneq ($(filter-out 0,$(MAKELEVEL)),)
ifeq ($(MAKECMDGOALS),lean)
compiled_judge_without_installer += lean
endif
endif
endif
endif
endif
"""
    selected = f"""compiled_judge_standalone := $(and $(wildcard {PROFILE}),$(wildcard {DRIVER_PIN}))
compiled_judge_ancestor := $(if $(wildcard {LOCK}),,$(and $(wildcard {DRIVER_PIN}),$(wildcard {OLD_RUNTIME_PIN})))
ifneq ($(or $(compiled_judge_standalone),$(compiled_judge_ancestor)),)
compiled_judge_without_installer := compiled-judge-test
ifeq ($(value TRURETURING_COMPILED_JUDGE_RUNTIME),1)
ifneq ($(filter-out 0,$(MAKELEVEL)),)
ifeq ($(MAKECMDGOALS),lean)
compiled_judge_without_installer += lean
endif
endif
endif
endif
"""
    make = replace_once(make, previous, selected)
    # Resolve each pin in its own scope. The launcher and its driver start in CURDIR.
    driver_mise = ('MISE_OVERRIDE_CONFIG_FILENAMES=compiled-judge.toml '
                   'MISE_CEILING_PATHS="$(CURDIR)/.config/mise" mise -C "$(CURDIR)/.config/mise/conf.d"')
    runtime_mise = ('MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml '
                    'MISE_CEILING_PATHS="$(CURDIR)/Meta" mise -C "$(CURDIR)/Meta/compiled-judge-test"')
    recipe = [
        "compiled-judge-test:",
        "ifneq ($(compiled_judge_standalone),)",
        "\t@set -e; " + "\\",
        f"\t  {driver_mise} install http:{DRIVER}; " + "\\",
        f'\t  driver="$$( {driver_mise} which {DRIVER} --tool http:{DRIVER})"; ' + "\\",
        f"\t  {runtime_mise} install http:{RUNTIME}; " + "\\",
        f'\t  runtime="$$( {runtime_mise} which {RUNTIME} --tool http:{RUNTIME})"; ' + "\\",
        '\t  PATH="$${driver%/*}:$$PATH" "$$runtime" --host-root "$(CURDIR)" --standalone',
        "else ifneq ($(filter compiled-judge-test,$(compiled_judge_without_installer)),)",
    ]
    make = replace_once(make, "compiled-judge-test:\nifneq ($(filter compiled-judge-test,$(compiled_judge_without_installer)),)",
                        "\n".join(recipe))
    old = "根 `make compiled-judge-test` 只委托 `tools/scripts/compiled-judge-test.sh`，脚本经 `make lean` 构建测试库与两个程序，再运行判官测试。"
    new = ("根 `make compiled-judge-test` 在 `Meta/compiled-judge-test/mise.toml` 存在时选用独立判官 runtime，"
           "配合原 driver pin，经 `make lean` 构建测试库与程序，再运行判官和 typed-capacity 测试。"
           "撤下该 profile 恢复原入口，有整包锁时由聚合安装与 driver 运行，去锁时沿用原 runtime pin。")
    return {"Makefile": make.encode(), PROFILE: profile_bytes(release),
            GUIDE: replace_once(source(GUIDE).decode(), old, new).encode(),
            REGISTRY: register(source(REGISTRY).decode(), PROFILE, "Meta/cache-build-work/mise.toml").encode()}
