#!/usr/bin/env python3
"""Qualify the live seed shell against the exact host sources and installed releases."""
import argparse
import platform as machine
import shlex
import shutil
import sys
import tarfile

from contract import *
from fixtures import Release, commit, encode, fixture_archive, git as fixture_git, hit, manifest, off_lane, prepare_source, put

PHASES = ("historical", "warm", "cold", "rollback-warm", "rollback-cold", "restored-warm", "restored-cold")
CASES = {
    "hit": ("1 of 2", None),
    "owner": ("1 of 2", None),
    "empty": ("0 of 0", None),
    "absent": ("0 of 2", None),
    "foreign-source": (None, "report lane differs from the pinned source or plan"),
    "outside-lane": (None, "report lane differs from the pinned source or plan"),
    "wrong-mathlib": ("0 of 2", "differs from the pinned mathlib"),
    "wrong-inputs": ("0 of 2", "differ from the pinned checkout"),
    "damaged": ("0 of 2", "Release asset readback differs from metadata"),
}
HITS = ("hit", "owner")


def phase_cases(phase):
    return CASES if phase in PHASES[:3] else {"hit": CASES["hit"]}


def file_bytes(repository, revision, path):
    if repository.is_dir() and (repository / "HEAD").is_file():
        return cmd("git", "--git-dir", repository, "show", f"{revision}:{path}")
    return cmd("git", "-C", repository, "show", f"{revision}:{path}")


def clean_env():
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("MISE_", "TRURETURING_")) and key not in ("PYTHONPATH", "GH_TOKEN", "GITHUB_TOKEN")}
    return env | {"MISE_ACTIVATE_AGGRESSIVE": "1", "MISE_QUIET": "1", "PYTHONDONTWRITEBYTECODE": "1",
                  "DOTNET_CLI_TELEMETRY_OPTOUT": "1", "DOTNET_NOLOGO": "1"}


def mise_state(root, env):
    return env | {f"MISE_{name.upper()}_DIR": str(root / name) for name in ("data", "cache", "config", "state")}


def configure(root, data, env):
    options = env | {"MISE_CEILING_PATHS": str(root.parent)}
    pin = put(root, "mise.toml", data)
    subprocess.run(["mise", "trust", pin], cwd=root, env=options, check=True, capture_output=True)
    return options


def mise(root, env, *args):
    return cmd("mise", "-C", root, *args, env=env, text=True, timeout=150).strip()


def archives(root, profile_bytes, platform_key):
    rows = pin_rows(profile_bytes, platform_key)
    downloaded = {}
    for name, pin in rows.items():
        path = root / (name + ".tar.gz")
        cmd("curl", "--fail", "--location", "--silent", "--show-error", "--max-time", "90", pin["url"], "-o", path)
        require("sha256:" + sha(path.read_bytes()) == pin["checksum"], f"download mismatch for {name}")
        downloaded[name] = path
    return downloaded


def install(profile_path, data, platform_key, env):
    options = configure(profile_path, data, env)
    mise(profile_path, options, "install", "http:" + TOOL, "http:" + READER)
    rows = pin_rows(data, platform_key)
    roots = {name: Path(mise(profile_path, options, "where", "http:" + name)) for name in rows}
    for name, installed in roots.items():
        require(installed.name == rows[name]["version"] and installed.is_relative_to(Path(env["MISE_DATA_DIR"])),
                f"mise selected unexpected {name} install {installed}")
    return roots


def binding(profiles, roots, platform_key, public_archives, rollback):
    pins = pin_rows(profiles, platform_key)
    with tarfile.open(public_archives[READER], "r:gz") as package:
        reader_files = {name: sha(package.extractfile(name).read()) for name in READER_FILES}
    require(reader_files == {name: sha((roots[READER] / name).read_bytes()) for name in READER_FILES},
            "#164 reader files differ from the public asset")
    executable = roots[TOOL] / TOOL
    if rollback:
        require(not executable.exists() and pins[TOOL]["checksum"] == pins[READER]["checksum"]
                and pins[TOOL]["url"] == pins[READER]["url"], "single-pin rollback still exposes the seed executable")
        binary = None
    else:
        with tarfile.open(public_archives[TOOL], "r:gz") as package:
            artifact, = [m for m in package.getmembers() if Path(m.name).name == TOOL and m.isfile()]
            binary = sha(package.extractfile(artifact).read())
        require(executable.is_file() and os.access(executable, os.X_OK) and sha(executable.read_bytes()) == binary,
                "selected seed executable differs from the native release")
    return dict(profile_sha256=sha(profiles), pins=pins, reader_files=reader_files, binary_sha256=binary)


def historical_archive(destination, from_source, aggregate, supplied, env):
    installer = put(destination, INSTALLER, from_source(INSTALLER))
    put(destination, PIN, from_source(PIN))
    fixture_git(destination, "init", "--quiet")
    command = [sys.executable, "-I", "-B", installer, "--archive-only"]
    if supplied:
        require(sha(supplied.read_bytes()) == aggregate["sha256"], "supplied historical archive has another digest")
        command.extend(["--archive", supplied])
    result = subprocess.run(command, cwd=destination, env=env, text=True, capture_output=True, timeout=150)
    if result.returncode:
        raise RuntimeError(result.stdout + result.stderr)
    path = destination / "build/tools-releases" / (aggregate["sha256"] + ".tar.gz")
    require(sha(path.read_bytes()) == aggregate["sha256"]
            == (destination / "tools/.release-sha256").read_text().strip(), "historical archive mismatch")
    selected = {name: sha((destination / name).read_bytes()) for name in READER_FILES}
    return {"aggregate": aggregate, "archive_sha256": sha(path.read_bytes()), "reader_files": selected}


def source_tests(root, source, tests, env, name, output):
    for path in (*HELPERS, *TEST_SUPPORT, "Makefile", WORKFLOW, *(test[-1] for test in tests)):
        put(root, path, source(path))
    observed = {}
    for command in tests:
        result = subprocess.run(command, cwd=root, env=env, text=True, capture_output=True, timeout=120)
        observed[shlex.join(command)] = result.returncode
        put(output, f"{name}/{Path(command[-1]).name}.log", result.stdout + result.stderr)
        require(result.returncode == 0, f"{name}: {shlex.join(command)} failed\n{result.stdout}{result.stderr}")
    return observed


def replay(cfg_path, repository, output, supplied):
    cfg = read(cfg_path)
    output.mkdir(parents=True, exist_ok=True)
    os_name, arch = machine.system(), machine.machine()
    platform_key, = [row[2] for row in RUNNERS.values() if row[:2] == (os_name, arch)]
    revisions = {key: cfg[key] for key in ("base", "head", "rollback")}

    def source(phase, path):
        data = file_bytes(repository, revisions[phase], path)
        require(sha(data) == cfg["hashes"][phase][path], f"{phase} {path} differs from staged tree")
        return data

    for phase, names in cfg["hashes"].items():
        for name in names:
            source(phase, name)
    base = lambda path: source("base", path)
    reader = base(READER_PROFILE)
    current_profile = source("head", PROFILE)
    rollback_profile = source("rollback", PROFILE)
    require(sha(reader) == cfg["reader_sha256"] and current_profile == profile(cfg["release"], reader)
            and rollback_profile == profile(cfg["release"], reader, rollback=True), "staged profiles do not match the release")
    genuine = clean_env()
    with tempfile.TemporaryDirectory(dir=output) as directory:
        scratch = Path(directory)
        root, historical, runner = (scratch / name for name in ("source", "historical", "runner"))
        runner.mkdir()
        public_archives = archives(scratch, current_profile, platform_key)
        archive_receipt = historical_archive(historical, base, cfg["aggregate"], supplied, genuine)

        states = {kind: mise_state(scratch / ("mise-" + kind), genuine) for kind in ("warm", "cold")}
        profile_path = scratch / "bootstrap" / "seed"
        roots = install(profile_path, current_profile, platform_key, states["cold"])
        support = roots[READER]
        bindings = {}
        updated_tools = {}
        historical_gates = source_tests(historical, base, cfg["tests"], genuine, "historical-tests", output)
        candidate_gate = scratch / "candidate-gate"
        candidate_gate.mkdir()
        shutil.copytree(historical / "tools", candidate_gate / "tools")
        candidate_gates = source_tests(candidate_gate, lambda path: source("head", path), cfg["tests"], genuine, "candidate-tests", output)
        put(candidate_gate, PROFILE, current_profile)
        put(candidate_gate, ENTRY, source("head", ENTRY))
        entry = [sys.executable, "-I", "-B", ENTRY]
        result = subprocess.run(entry, cwd=candidate_gate, env=states["cold"], text=True, capture_output=True, timeout=120)
        put(output, "candidate-tests/entry.log", result.stdout + result.stderr)
        require(result.returncode == 0, "registered independent entry test failed\n" + result.stdout + result.stderr)
        require(sha((candidate_gate / ENTRY).read_bytes()) == cfg["hashes"]["head"][ENTRY], "entry test bytes differ")
        fixture_source = prepare_source(root, base, support)
        producer_tools = scratch / "fixture-tools"
        (root / "tools").rename(producer_tools)
        shutil.copytree(historical / "tools", root / "tools")
        loader = "scripts/report/lean-report-selection.py"
        require((root / "tools" / loader).read_bytes() == (producer_tools / loader).read_bytes(),
                "aggregate and #164 source-selection loader differ")
        shutil.copytree(producer_tools, root / "tools", dirs_exist_ok=True)
        put(root, ".git/info/exclude", "/tools/\n")
        sys.path[:0] = [str(root / "tools/scripts/worktree"), str(root / "tools/lean-inspector")]
        fixture = Release(scratch)
        fixture.source = fixture_source
        plan, expected, corruptible, archive_sha = fixture_archive(root, fixture, fixture_source)
        put(root, ".github/lane-fixture-note", "workflow revision distinct from producer\n")
        other_sha = commit(root, "Different protected workflow revision")
        fixture_git(root, "checkout", "--detach", fixture_source)
        server = scratch / "git"
        endpoint = server / (REPO + ".git")
        endpoint.parent.mkdir(parents=True)
        cmd("git", "clone", "--quiet", "--bare", root, endpoint)
        fixture_git(endpoint, "config", "uploadpack.allowFilter", "true")
        for rev in (fixture_source, other_sha):
            fixture.revisions[rev] = {path: base(path) for path in HELPERS}
        standard = dict(fixture.assets)
        owner = dict(schema="report-progress-v1", layout_kind="compiler-owners", source=fixture_source,
                     mathlib=plan["mathlib"], mathlib_version=plan["mathlib_version"],
                     groups={"D5.Fixture": {"members": {name: plan["targets"][name]["key"] for name in (hit, off_lane)}}})
        owner_assets = {(plan["version"], "report-compiler-owners-v1.json"): encode(owner),
                        (corruptible[0], f'{plan["mathlib_version"]}-D5.Fixture.tar.gz-report'): standard[corruptible]}

        # The fixture serves scenario facts. Authenticated package reads happen before this proxy is active.
        rows = {}
        report = root / "report-workflow"
        for path in HELPERS:
            put(report, path, source("head", path))
        put(report, READER_FILES[0], "raise RuntimeError('workflow tools shadowed the pinned reader')\n")
        with fixture.serve() as proxy:
            fixture_env = dict(HTTPS_PROXY=proxy, https_proxy=proxy, NO_PROXY="127.0.0.1", no_proxy="127.0.0.1",
                               SSL_CERT_FILE=str(fixture.cert), CURL_CA_BUNDLE=str(fixture.cert),
                               GH_TOKEN="local-release-fixture", GITHUB_REPOSITORY=REPO, GITHUB_SERVER_URL=server.as_uri(),
                               RUNNER_TEMP=str(runner), GITHUB_WORKSPACE=str(root), COMPILER_SOURCE=fixture_source,
                               STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS="40", LEAN_MODULE_ACTIONS_CACHE="0")
            historical_tools = scratch / "archived-tools"
            for phase in PHASES:
                warm = phase == "historical" or phase.endswith("warm")
                if warm and historical_tools.exists():
                    shutil.rmtree(root / "tools")
                    historical_tools.rename(root / "tools")
                elif not warm and not historical_tools.exists():
                    (root / "tools").rename(historical_tools)
                    shutil.copytree(producer_tools, root / "tools")
                require((root / "tools/.release-sha256").is_file() == warm, "wrong aggregate state")
                if not warm:
                    require(all(not (root / name).exists() for name in READER_FILES), "archive-free source has a reader")
                if phase != "historical":
                    kind = "warm" if warm else "cold"
                    state = states[kind]
                    rollback = phase.startswith("rollback-")
                    restoring = phase.startswith("restored-")
                    if restoring:
                        # Exercise a fresh install after switching the same checkout back to the public pin.
                        shutil.rmtree(updated_tools[kind])
                    phase_profile = rollback_profile if rollback else current_profile
                    roots = install(report / Path(PROFILE).parent, phase_profile, platform_key, state)
                    bindings[phase] = binding(phase_profile, roots, platform_key, public_archives, rollback)
                    if not rollback:
                        updated_tools[kind] = roots[TOOL]
                shadow = root / READER_FILES[1]
                old = shadow.read_bytes() if warm else None
                if warm and phase != "historical":
                    shadow.write_text("raise RuntimeError('source tools shadowed the pinned reader')\n")
                try:
                    rows[phase] = {}
                    for relation, revision in (("same", fixture_source), ("different", other_sha)):
                        fixture.tip = revision
                        result_rows = {}
                        rows[phase][relation] = result_rows
                        for case, (count, error) in phase_cases(phase).items():
                            fixture.assets = owner_assets if case == "owner" else {} if case == "absent" else standard
                            fixture.corrupted = corruptible if case == "damaged" else None
                            fixture.requests.clear()
                            shutil.rmtree(root / ".lake/build", ignore_errors=True)
                            shutil.rmtree(runner / "report-worker-helpers", ignore_errors=True)
                            wanted = dict(plan)
                            lane = {"empty": 1, "outside-lane": 3}.get(case, 0)
                            if case == "foreign-source":
                                wanted["source"] = "0" * 40
                            elif case == "wrong-mathlib":
                                wanted["mathlib_version"] = "v4.99.0"
                            elif case == "wrong-inputs":
                                wanted["targets"] = plan["targets"] | {hit: {"key": "0" * 64}}
                            put(runner, "module-plan.json", encode(wanted))
                            workflow_phase = "base" if phase == "historical" else "rollback" if phase.startswith("rollback-") else "head"
                            command = shell(source(workflow_phase, WORKFLOW).decode())
                            env = (genuine if phase == "historical" else state) | fixture_env | {
                                "WORKFLOW_SHA": revision, "MODULE_LANE": str(lane)}
                            result = subprocess.run(["bash", "-e", "-o", "pipefail", "-c", command],
                                                    cwd=root, env=env, text=True, capture_output=True, timeout=95)
                            row = dict(exit=result.returncode, stdout=result.stdout.strip(), stderr=result.stderr.strip(),
                                       files=manifest(root), requests=list(fixture.requests), workflow=revision, source=fixture_source,
                                       historical_archive=warm, lane=lane, host_workflow=revisions[workflow_phase])
                            result_rows[case] = row
                            put(output, f"scenarios/{phase}/{relation}/{case}.json", json.dumps(row, indent=2) + "\n")
                            check_row(row, phase, relation, case, count, error, expected)
                            if phase != "historical" and not phase.startswith("rollback-"):
                                compare(row, rows["historical"][relation][case])
                finally:
                    if old is not None:
                        shadow.write_bytes(old)

        record = dict(platform=[os_name, arch], config_sha256=sha(cfg_path.read_bytes()), base=cfg["base"], head=cfg["head"],
                      fixture_sha={"producer": fixture_source, "different": other_sha}, expected=expected,
                      fixture_report_archive_sha256=archive_sha, historical=archive_receipt, bindings=bindings, rows=rows,
                      tests={"historical": historical_gates, "candidate": candidate_gates, "entry": result.returncode},
                      ci_run={key: os.environ.get(var) for key, var in
                              (("id", "GITHUB_RUN_ID"), ("attempt", "GITHUB_RUN_ATTEMPT"), ("head", "GITHUB_SHA"))})
        verify(cfg, record, record["config_sha256"], record["platform"], record["ci_run"])
        save(output / "results.json", record)
        print(output / "results.json", flush=True)


def check_row(row, phase, relation, case, count, error, expected):
    rollback = phase.startswith("rollback-")
    wants_files = not rollback and case in HITS
    require(row["files"] == (expected if wants_files else {}), f"{phase}/{relation}/{case} installed unexpected facets: {row}")
    require((row["workflow"] == row["source"]) == (relation == "same")
            and row["historical_archive"] == (phase == "historical" or phase.endswith("warm")), f"{phase} fixture identity differs")
    reads = row["requests"]
    require(all(domain in ("api.github.com", "github.com", "raw.githubusercontent.com") for domain, _ in reads), "unexpected HTTP operation")
    raw = [path for domain, path in reads if domain == "raw.githubusercontent.com"]
    require(len(raw) == (4 if phase == "historical" and relation == "different" else 0), f"{phase} fetched wrong helpers")
    if rollback:
        require(row["exit"] == 127 and not reads and TOOL in row["stderr"], f"rollback did not remove the command: {row}")
    elif count is None:
        require(row["exit"] == 1 and error in row["stderr"] and len(reads) == len(raw), f"preflight failure differs: {row}")
    else:
        line = f'Final report lane {row["lane"]}: seeded {count} facets from {row["source"]}'
        require(row["exit"] == 0 and row["stdout"] == line and (error in row["stderr"] if error else "Early report" not in row["stderr"]),
                f"seed shell differs for {phase}/{relation}/{case}: {row}")
        require(any(domain == "api.github.com" for domain, _ in reads)
                and (case not in (*HITS, "damaged") or any(domain == "github.com" for domain, _ in reads)),
                f"no bounded Release read for {case}: {row}")


def compare(row, old):
    require(all(row[key] == old[key] for key in ("exit", "stdout", "files")) and
            [read for read in old["requests"] if read[0] != "raw.githubusercontent.com"] == row["requests"],
            "candidate differs from historical exit, output, report facets or Release reads")


def verify(cfg, data, cfg_sha, system, ci_run):
    require(data["config_sha256"] == cfg_sha and data["base"] == cfg["base"] and data["head"] == cfg["head"]
            and data["platform"] == system and data["ci_run"] == ci_run, "replay identity differs")
    platform_key, = [row[2] for row in RUNNERS.values() if list(row[:2]) == system]
    archive = data["historical"]
    require(archive["aggregate"] == cfg["aggregate"] and archive["archive_sha256"] == cfg["aggregate"]["sha256"]
            and set(archive["reader_files"]) == set(READER_FILES)
            and all(oid(value, 64) for value in archive["reader_files"].values()), "historical archive evidence differs")
    require(len(data["expected"]) == 3 and all(oid(value, 64) for value in data["expected"].values()),
            "expected ZIP, hash and trace")
    identities = data["fixture_sha"]
    require(identities["producer"] != identities["different"] and all(oid(value) for value in identities.values()),
            "invalid separate-workflow fixture")
    require(set(data["rows"]) == set(PHASES) and set(data["bindings"]) == set(PHASES[1:]), "missing replay phase")
    public = data["bindings"]["cold"]
    for phase in PHASES:
        expected_host = cfg["base"] if phase == "historical" else cfg["rollback"] if phase.startswith("rollback-") else cfg["head"]
        if phase != "historical":
            install_proof = data["bindings"][phase]
            require(install_proof["profile_sha256"] == cfg["hashes"]["rollback" if phase.startswith("rollback-") else "head"][PROFILE]
                    and install_proof["reader_files"] == public["reader_files"]
                    and set(install_proof["reader_files"]) == set(READER_FILES)
                    and all(oid(value, 64) for value in install_proof["reader_files"].values())
                    and install_proof["pins"][READER] == public["pins"][READER]
                    and install_proof["pins"][READER]["version"] == READER_VERSION,
                    f"{phase} did not keep the selected #164 reader")
            if phase.startswith("rollback-"):
                require(install_proof["binary_sha256"] is None and install_proof["pins"][TOOL] == public["pins"][READER],
                        "rollback selected another component")
            else:
                tag = cfg["release"]["tag"]
                require(install_proof == public and oid(install_proof["binary_sha256"], 64)
                        and public["pins"][TOOL] == dict(version=tag.removeprefix("final-report-seed-v"),
                            checksum="sha256:" + cfg["release"]["files"][asset(platform_key)],
                            url=f"{RELEASES}/download/{tag}/{asset(platform_key)}"), "public native asset identity differs")
        require(set(data["rows"][phase]) == {"same", "different"}, "SHA relation missing")
        for relation, cases in data["rows"][phase].items():
            require(set(cases) == set(phase_cases(phase)), f"{phase}/{relation} cases missing")
            for case, row in cases.items():
                require(row["host_workflow"] == expected_host and row["source"] == identities["producer"]
                        and row["workflow"] == identities["producer" if relation == "same" else "different"],
                        "workflow or producer SHA differs")
                check_row(row, phase, relation, case, *CASES[case], data["expected"])
                if phase != "historical" and not phase.startswith("rollback-"):
                    compare(row, data["rows"]["historical"][relation][case])
    require(data["tests"] == {"historical": {shlex.join(c): 0 for c in cfg["tests"]},
                             "candidate": {shlex.join(c): 0 for c in cfg["tests"]}, "entry": 0},
            "registered source tests missing or failed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path)
    parser.add_argument("out", type=Path)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--historical-archive", type=Path)
    args = parser.parse_args()
    replay(args.config.resolve(), args.repository.resolve(), args.out.resolve(),
           args.historical_archive.resolve() if args.historical_archive else None)
