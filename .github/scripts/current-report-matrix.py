"""Distribute the pinned current Lean/Scribe scope and collect its report bundles."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "tools/scripts/workflow"), str(ROOT / "tools/lean-inspector")]
import ci_contract
import ci_pr_lean
import publication

ROOTS_PER_BATCH = 80
ARGV_LIMIT = 60_000
MATRIX_LIMIT = 256


def reports(scope):
    targets = scope["targets"]
    definitions = scope["definitions"]
    if set(scope["paths"]) != set(definitions) or any(not roots for roots in definitions.values()):
        raise ValueError("Scribe documents must have their planned report roots")
    known = set(targets)
    if any(not known.issuperset(roots) for roots in definitions.values()):
        raise ValueError("Scribe document references unplanned report roots")
    # A document and all its anchors must stay in a single native report. Shared anchors
    # may occur in two independent reports, exactly as in pinned report_batches.
    groups = list(sorted(definitions.items()))
    anchored = {name for roots in definitions.values() for name in roots}
    groups.extend((None, [name]) for name in targets if name not in anchored)
    roots, docs = set(), {}
    for doc, anchors in groups:
        if roots and len(roots.union(anchors)) > ROOTS_PER_BATCH:
            yield from bounded_reports(roots, docs)
            roots, docs = set(), {}
        roots.update(anchors)
        if doc is not None:
            docs[doc] = anchors
    if roots:
        yield from bounded_reports(roots, docs)


def bounded_reports(roots, docs):
    scope = {"targets": sorted(roots), "paths": list(docs), "definitions": docs}
    for targets, paths in ci_pr_lean.report_batches(scope, ARGV_LIMIT):
        if sum(len(name) + 1 for name in targets) > ARGV_LIMIT:
            raise ValueError("a single Scribe document or module exceeds the native report argv limit")
        yield targets, paths


def layout(scope):
    ci_pr_lean.scope_modules(scope)
    work = list(reports(scope))
    count = min(len(work), MATRIX_LIMIT)
    return [work[i * len(work) // count:(i + 1) * len(work) // count] for i in range(count)]


def select(scope, batch, jobs):
    if not 0 <= batch < len(jobs):
        raise ValueError(f"unknown report batch {batch}")
    paths = [path for _, docs in jobs[batch] for path in docs]
    return {**scope, "targets": sorted({name for targets, _ in jobs[batch] for name in targets}),
            "paths": paths, "definitions": {path: scope["definitions"][path] for path in paths},
            "programs": scope["programs"] if batch == 0 else []}


def sha(path):
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"missing regular file {path}")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def identity(plan):
    env = os.environ
    candidate = ci_contract.git(ROOT, "rev-parse", "HEAD").decode().strip()
    if candidate != env["GITHUB_SHA"] or not ci_contract.SHA.fullmatch(env["CI_BASE"]):
        raise ValueError("report candidate or base differs from verified CI checkout")
    plan_id = env["CURRENT_PLAN_ID"]
    if not re.fullmatch(r"[0-9a-zA-Z._-]+", plan_id):
        raise ValueError("invalid current plan artifact identity")
    return {"plan_id": plan_id, "scope": sha(plan), "manifest": sha(Path(env["CI_CHANGED_PATHS_FILE"])),
            "repository": env["GITHUB_REPOSITORY"], "run": env["GITHUB_RUN_ID"],
            "candidate": candidate, "base": env["CI_BASE"]}


def run_programs(programs, env):
    if not programs:
        return
    lake = ["bash", "tools/scripts/worktree/lean-cache-run.sh", "lake"]
    subprocess.run([*lake, "-d", "tools/lean-inspector-reg", "build", *["+" + module for module in programs]],
                   env=env, check=True)
    internal = [name for name in programs if Path("src", *name.split(".")).with_suffix(".lean").is_file()]
    if internal and tomllib.loads(Path("lakefile.toml").read_text()).get("testDriver"):
        subprocess.run([*lake, "test", "--", *internal], env=env, check=True)


def evidence_files(directory, count):
    files = {}
    for index in range(count):
        for suffix in publication.SUFFIXES:
            member = publication.member(directory / f"report-{index}.json", suffix)
            if not member.is_file() or member.stat().st_size == 0:
                raise ValueError(f"missing report bundle member {member.name}")
            files[member.name] = sha(member)
    return files


def build(plan, batch, scope, jobs, directory):
    assigned = select(scope, batch, jobs)
    binding = identity(plan)
    directory = directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    if any(directory.iterdir()):
        raise ValueError(f"report output must be empty: {directory}")
    env = dict(os.environ, FULL_BUILD="0")
    if not env.get("STRATALINT_LEAN_PRODUCER_DLL"):
        env["STRATALINT_LEAN_PRODUCER_DLL"] = subprocess.check_output([
            "bash", "tools/scripts/workflow/judge-lean-producer.sh", str(Path(ci_pr_lean.CLI).parent)],
            text=True).strip()
    run_programs(assigned["programs"], env)
    scribe_env = env.copy()
    if "COMPlus_GCConserveMemory" not in scribe_env:
        scribe_env.setdefault("DOTNET_GCConserveMemory", "9")
    with tempfile.TemporaryDirectory(prefix="current-report-work-", dir=directory.parent) as working:
        working = Path(working)
        roots, documents = working / "roots", working / "documents"
        for index, (targets, paths) in enumerate(jobs[batch]):
            report = working / f"report-{index}.json"
            argument = "LEAN_TARGETS=" + " ".join(targets)
            subprocess.run(["make", "lean-report-prepare", argument], env=env, check=True)
            subprocess.run(["make", "lean-report-scoped", argument], env=dict(env, LEAN_REPORT=str(report),
                           LEAN_NUM_THREADS="1"), check=True)
            ci_contract.write_paths(roots, [name.replace(".", "/") + ".lean" for name in targets])
            ci_contract.write_paths(documents, paths)
            subprocess.run([*ci_pr_lean.SCRIBE, "content-check", "--scoped", "--report", str(report),
                            "--targets-from", str(roots), "--paths-from", str(documents)], env=scribe_env, check=True)
        files = evidence_files(working, len(jobs[batch]))
        # The native producer also writes diagnostic directories beside each report.
        # Publish only completed report bundles and their receipt as one directory.
        staged = working / "artifact"
        staged.mkdir()
        for name in files:
            (working / name).rename(staged / name)
        receipt = {**binding, "batch": batch, "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]), "files": files}
        (staged / "receipt.json").write_text(json.dumps(receipt, sort_keys=True))
        staged.replace(directory)


def collect(plan, jobs, directory, output):
    expected = identity(plan)
    attempt = int(os.environ["GITHUB_RUN_ATTEMPT"])
    pattern = re.compile(r"current-reports-" + re.escape(expected["plan_id"]) + r"-(0|[1-9][0-9]*)-([1-9][0-9]*)")
    selected = {}
    for item in directory.iterdir():
        match = pattern.fullmatch(item.name)
        if not match or item.is_symlink() or not item.is_dir():
            raise ValueError(f"unexpected report artifact {item.name}")
        batch, version = map(int, match.groups())
        if batch >= len(jobs) or version > attempt:
            raise ValueError(f"unexpected report batch or run attempt: {item.name}")
        if batch not in selected or selected[batch][0] < version:
            selected[batch] = (version, item)
    if set(selected) != set(range(len(jobs))):
        raise ValueError("incomplete current report matrix")
    paths = []
    for batch, work in enumerate(jobs):
        version, item = selected[batch]
        receipt = item / "receipt.json"
        if receipt.is_symlink() or not receipt.is_file():
            raise ValueError(f"missing report receipt: {item.name}")
        files = evidence_files(item, len(work))
        claimed = json.loads(receipt.read_bytes(), object_pairs_hook=ci_contract.unique)
        if (set(p.name for p in item.iterdir()) != {"receipt.json", *files}
                or claimed != {**expected, "batch": batch, "attempt": version, "files": files}):
            raise ValueError(f"report receipt or bundle mismatch: {item.name}")
        paths.extend(str((item / f"report-{index}.json").resolve()) for index in range(len(work)))
    ci_contract.write_paths(output, paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    for command in ("matrix", "select", "build", "collect"):
        mode = sub.add_parser(command)
        mode.add_argument("plan", type=Path)
        if command in ("select", "build"):
            mode.add_argument("batch", type=int)
        if command in ("build", "collect"):
            mode.add_argument("directory", type=Path)
        if command in ("select", "collect"):
            mode.add_argument("output", type=Path)
    args = parser.parse_args()
    scope = json.loads(args.plan.read_bytes(), object_pairs_hook=ci_contract.unique)
    jobs = layout(scope)
    if args.command == "matrix":
        print(json.dumps({"include": [{"batch": i} for i in range(len(jobs))] if len(jobs) >= 2 else []}))
    elif args.command == "select":
        args.output.write_text(json.dumps(select(scope, args.batch, jobs)))
    elif args.command == "build":
        build(args.plan, args.batch, scope, jobs, args.directory)
    else:
        collect(args.plan, jobs, args.directory, args.output)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode if error.returncode > 0 else 128 - error.returncode)
    except (ValueError, KeyError, TypeError, OSError) as error:
        sys.exit(f"CURRENT_REPORT_MATRIX_ERROR {error}")
