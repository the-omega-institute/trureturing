"""Dispatch bounded report work from one protected publisher observing a pinned release."""

from importlib import import_module
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
from datetime import datetime

from report_progress_stats import artifact_prefix as artifact_name, artifact_stats, with_stats

common = import_module("compiler-release-coordinator")
REPOSITORY = "the-omega-institute/trureturing"
WORKFLOW = "report-release-publish.yml"
WORKER = re.compile(r"Report worker ([1-9][0-9]*)/([1-9][0-9]*) (backlog|current)/([1-9][0-9]*)/(0|[1-9][0-9]*)")
POLL = 30


def title(args):
    return "Report worker {owner_run}/{owner_attempt} {phase}/{batch}/{lane}".format(**args)


def dispatched_run(rows, worker):
    matches = [row["id"] for row in rows if row["display_title"] == worker]
    if len(matches) > 1:
        raise ValueError("duplicate report dispatch " + worker)
    return matches[0] if matches else None


def verify_worker(api, env):
    if (env.get("GITHUB_REPOSITORY") != REPOSITORY or env.get("GITHUB_REF") != "refs/heads/dev"
            or env.get("GITHUB_REF_PROTECTED") != "true" or env.get("GITHUB_EVENT_NAME") != "workflow_dispatch"
            or env.get("GITHUB_ACTOR") != "github-actions[bot]" or env.get("GITHUB_TRIGGERING_ACTOR") != "github-actions[bot]"
            or env.get("GITHUB_WORKFLOW_REF") != f"{REPOSITORY}/.github/workflows/{WORKFLOW}@refs/heads/dev"):
        raise ValueError("expected a protected report worker dispatch")
    args = {k: env[k.upper()] for k in ("owner_run", "owner_attempt", "phase", "batch", "lane")}
    if not WORKER.fullmatch(title(args)) or int(args["lane"]) >= 64:
        raise ValueError("invalid report worker identity")
    parent = api.json("actions/runs/" + args["owner_run"])
    if (parent.get("path") != ".github/workflows/" + WORKFLOW or parent["status"] != "in_progress"
            or parent["id"] != int(args["owner_run"]) or parent["run_attempt"] != int(args["owner_attempt"])
            or parent["repository"]["full_name"] != REPOSITORY or parent["head_repository"]["full_name"] != REPOSITORY
            or parent["head_branch"] != "dev" or not re.fullmatch("[0-9a-f]{40}", parent["head_sha"])
            or not (parent["event"] in ("schedule", "workflow_run") or (parent["event"] == "workflow_dispatch"
                    and parent["actor"]["login"] == parent["triggering_actor"]["login"] == "loning"))):
        raise ValueError("dispatch owner is not the active exclusive report publisher")
    artifact = api.json(f"actions/artifacts/{common.positive(env['ARTIFACT'])}")
    owner = artifact["workflow_run"]
    prefix, source, _ = artifact_stats(artifact["name"])
    if ((source is not None and source != env.get("SOURCE")) or prefix != artifact_name(args["phase"], args["owner_attempt"], args["batch"])
            or artifact["expired"] or owner["id"] != parent["id"] or owner["head_sha"] != parent["head_sha"]
            or not re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"])):
        raise ValueError("batch artifact does not belong to the active report owner")
    prefix = f"{REPOSITORY}/.github/workflows/ci-lean-report-source.yml@"
    helpers = [r["sha"] for r in parent["referenced_workflows"] if r["path"] == prefix + r["sha"]
               and r["ref"] == "refs/heads/dev" and re.fullmatch("[0-9a-f]{40}", r["sha"])]
    jobs = api.json(f"actions/runs/{parent['id']}/attempts/{parent['run_attempt']}/jobs?per_page=100", pages=True)
    owners = [job for page in jobs for job in page["jobs"] if job["name"].removeprefix("writer / ") == args["phase"] + " / coordinate"
              and job["run_id"] == parent["id"] and job["run_attempt"] == parent["run_attempt"]
              and job["status"] == "in_progress"
              and datetime.fromisoformat(job["started_at"]) <= datetime.fromisoformat(artifact["created_at"])]
    if len(owners) != 1 or len(set(helpers)) != 1:
        raise ValueError("report batch lacks its active phase coordinator or protected workflow revision")
    return helpers[0]


def retry_observation(operation, *args, rate_limits_only=False, **options):
    delay = 60
    transient_attempt = 0
    while True:
        try:
            return operation(*args, **options)
        except (RuntimeError, subprocess.CalledProcessError) as error:
            diagnostic = f"{error} {getattr(error, 'stderr', '')}".lower()
            if rate_limits_only:
                response = (getattr(error, "stderr", "") or "").strip().lower()
                if not (response.endswith("(http 429)") or
                        (response.endswith("(http 403)") and "rate limit" in response)):
                    raise
            elif ("http 429" not in diagnostic and "api rate limit exceeded" not in diagnostic
                  and "secondary rate limit" not in diagnostic):
                if (transient_attempt >= 5 or not (
                        re.search(r"\bhttp (408|500|502|503|504|618)\b", diagnostic)
                        or "github connection interrupted" in diagnostic)):
                    raise
                wait = 5 * 2 ** transient_attempt
                transient_attempt += 1
                print(f"GitHub read interrupted during {operation.__name__}. Retrying in {wait}s.", flush=True)
                time.sleep(wait)
                continue
        # Paginated gh responses omit headers. Read the reset time with the same installation token.
        wait = delay
        try:
            quota = json.loads(subprocess.check_output(["gh", "api", "rate_limit", "--jq", ".resources.core"],
                                                       timeout=30))
            if quota["remaining"] == 0:
                wait = max(1, int(quota["reset"]) - int(time.time()) + 1)
        except (OSError, subprocess.SubprocessError, KeyError, TypeError, ValueError):
            pass
        print(f"GitHub rate limit during {operation.__name__}. Resuming in {wait}s.", flush=True)
        time.sleep(wait)
        delay = min(delay * 2, 900)


class Dispatch(common.GitHubAPI):
    def __init__(self):
        super().__init__(REPOSITORY)
        self.path = "actions/workflows/" + WORKFLOW
        self.parent = os.environ["GITHUB_RUN_ID"]
        self.attempt = os.environ["GITHUB_RUN_ATTEMPT"]
        self.phase = os.environ["PHASE"]

    def children(self, *, status=None, since=None):
        query = "?event=workflow_dispatch&branch=dev&per_page=100"
        if status:
            query += "&status=" + status
        if since:
            query += "&created=%3E%3D" + since
        pages = retry_observation(self.json, self.path + "/runs" + query, pages=True)
        return [r for page in pages for r in page["workflow_runs"] if WORKER.fullmatch(r["display_title"])
                and r["actor"]["login"] == "github-actions[bot]" and r["head_repository"]["full_name"] == REPOSITORY]

    def dispatch(self, batch, lane, artifact, plan, parent) -> int | str:
        args = dict(owner_run=self.parent, owner_attempt=self.attempt, phase=self.phase, batch=str(batch),
                    lane=str(lane), artifact=str(artifact), source=plan["source"], compiler_run=str(parent[0]),
                    compiler_attempt=str(parent[1]))
        worker = title(args)
        since = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 120))
        try:
            result = self.json(self.path + "/dispatches", payload=dict(ref="dev", inputs=args, return_run_details=True))
            if identifier := common.run_id(result):
                return identifier
        except common.DispatchRejected:
            raise
        except (RuntimeError, subprocess.SubprocessError, ValueError) as error:
            print(f"Checking whether GitHub accepted {worker}: {error}", flush=True)
        for delay in (1, 4, 10, 20, 40):
            time.sleep(delay)
            if identifier := dispatched_run(self.children(since=since), worker):
                return identifier
        print(f"GitHub did not confirm {worker}. Reserving the assignment for reconciliation.", flush=True)
        return worker


def upload(directory, name):
    action = Path(os.environ["GITHUB_WORKSPACE"]) / "report-workflow-uploader/dist/upload/index.js"
    with tempfile.TemporaryDirectory() as scratch:
        output = Path(scratch) / "outputs"
        output.touch()
        env = dict(os.environ, GITHUB_OUTPUT=str(output))
        env.update({"INPUT_NAME": name, "INPUT_PATH": str(directory), "INPUT_IF-NO-FILES-FOUND": "error",
                    "INPUT_RETENTION-DAYS": "1", "INPUT_COMPRESSION-LEVEL": "3",
                    "INPUT_OVERWRITE": "false", "INPUT_INCLUDE-HIDDEN-FILES": "false"})
        subprocess.run(["node", str(action)], env=env, check=True)
        # @actions/core writes multiline output records with a random delimiter.
        data = output.read_text()
        found = re.search(r"^artifact-id<<([^\n]+)\n([1-9][0-9]*)\n\1$", data, re.M)
        if not found:
            raise ValueError("upload action returned no report work artifact")
        return int(found[2])


def stage_batch(dispatch, execution, stage, batch):
    # Finalization may have succeeded remotely. Reserve a fresh immutable name on retry.
    for attempt in range(3):
        batch += 1
        name = with_stats(artifact_name(dispatch.phase, dispatch.attempt, batch), execution)
        try:
            return batch, stage(execution, name)
        except subprocess.CalledProcessError:
            if attempt == 2:
                raise
            delay = 10 * 2 ** attempt
            print(f"Report assignment upload for {name} failed. Retrying in {delay}s.", flush=True)
            time.sleep(delay)


def check_dispatch(free, occupied, lanes):
    if runtime := os.environ.get("TRURETURING_REPORT_DISPATCH"):
        from restore_report_progress import _archive_checks
        request = [free, sorted(occupied), [lane["modules"] for lane in lanes]]
        result = _archive_checks(runtime)("report-dispatch", request)
        if result == "admit":
            return
        if result == "capacity":
            raise ValueError("report planner exceeded available worker slots")
        raise ValueError("empty or overlapping report batch")
    # Older publishers do not expose the admission command.
    if len(lanes) > free:
        raise ValueError("report planner exceeded available worker slots")
    for lane in lanes:
        names = set(lane["modules"])
        if not names or occupied & names:
            raise ValueError("empty or overlapping report batch")
        occupied.update(names)


def supervise(dispatch, source, maximum, discover, stage, published):
    # Children of an earlier cancelled owner or retry must release their slots first.
    while True:
        old = [r for status in ("in_progress", "queued", "pending", "waiting") for r in dispatch.children(status=status)]
        if not old:
            break
        print(f"Waiting for {len(old)} previously dispatched report workers to finish.", flush=True)
        time.sleep(POLL)
    active = {}
    unconfirmed = {}
    cooldown = {}
    batch = 0
    compiler_published = False
    while True:
        if active or unconfirmed:
            since = min(start for _, start in (*active.values(), *unconfirmed.values()))
            rows = dispatch.children(since=since)
            recent = {row["id"]: row for row in rows}
            for worker in list(unconfirmed):
                if identifier := dispatched_run(rows, worker):
                    if identifier in active:
                        raise ValueError(f"Report run {identifier} has multiple assignments")
                    active[identifier] = unconfirmed.pop(worker)
                    print(f"Confirmed {worker} as run {identifier}.", flush=True)
            for identifier, (names, _) in list(active.items()):
                row = recent.get(identifier) or retry_observation(dispatch.json, f"actions/runs/{identifier}")
                if row["status"] == "completed":
                    wait = 60 if row["conclusion"] == "success" else 300
                    cooldown.update(dict.fromkeys(names, time.monotonic() + wait))
                    del active[identifier]
                    print(f"Report worker {identifier}: {row['conclusion']}; rechecking published modules.", flush=True)
        compiler_published = compiler_published or retry_observation(published)
        if compiler_published:
            if not active:
                # The final publisher can generate any missing reports from the complete compiler index.
                # A worker arriving after this coordinator exits cannot verify its active owner.
                if unconfirmed:
                    print(f"Leaving {len(unconfirmed)} unconfirmed assignments to the final publisher.", flush=True)
                print("Pinned compiler index published. Ready to complete and publish the report index.", flush=True)
                return
        elif (free := maximum - len(active) - len(unconfirmed)) > 0:
            cooldown = {n: until for n, until in cooldown.items() if until > time.monotonic()}
            occupied = set(cooldown)
            for names, _ in (*active.values(), *unconfirmed.values()):
                occupied.update(names)
            execution = retry_observation(discover, free, occupied)
            lanes = execution["lanes"] if execution else []
            if lanes:
                check_dispatch(free, occupied, lanes)
                batch, artifact = stage_batch(dispatch, execution, stage, batch)
                start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 120))
                for i, lane in enumerate(lanes):
                    owner = execution["parent"]
                    identifier = dispatch.dispatch(batch, i, artifact, {"source": source}, (owner["run"], owner["attempt"]))
                    assignment = set(lane["modules"]), start
                    if isinstance(identifier, str):
                        unconfirmed[identifier] = assignment
                    else:
                        if identifier in active:
                            raise ValueError(f"Report run {identifier} has multiple assignments")
                        active[identifier] = assignment
                        sample = lane["modules"][0]
                        print(f"Dispatched {len(lane['modules'])} report modules including {sample}: "
                              f"https://github.com/{REPOSITORY}/actions/runs/{identifier}", flush=True)
                    if i + 1 < len(lanes):
                        time.sleep(1)
            else:
                print(f"No additional report batch is ready. Active workers {len(active)}/{maximum}.", flush=True)
        time.sleep(POLL)


def refresh_compiler_session(source, session, preferred_run):
    from report_schedule import compiler_run, compiler_session, live
    if session:
        row = compiler_run(session["run"])
        same_attempt = row["run_attempt"] == session["attempt"]
        if same_attempt and live(row):
            return session
        replacement = compiler_session(source, preferred_run)
        return replacement or (session if same_attempt else None)
    return compiler_session(source, preferred_run)


def coordinate():
    from report_progress import ROOT, Remote, ReportCompilerInputs, check_inputs, prepare, publisher, write
    from report_schedule import read_compiler_plan
    from report_backlog import publication_status
    publisher("report")
    maximum = min(64, common.positive(os.environ["LEAN_REPORT_WORKERS"]))
    directory = Path(os.environ["RUNNER_TEMP"]) / "report-progress"
    source = os.environ["SOURCE"]
    if not re.fullmatch("[0-9a-f]{40}", source):
        raise ValueError("invalid report source")
    preferred_run = int(os.environ.get("PARENT_RUN") or 0) or None
    session = plan = inventory = None
    next_session_check = 0
    compiler = ReportCompilerInputs(ROOT)
    reports = Remote(ROOT, kind="report")

    def published():
        return publication_status("compiler", source) == "published"

    def discover(free, excluded):
        nonlocal preferred_run, session, plan, inventory, next_session_check
        if time.monotonic() >= next_session_check:
            observed = refresh_compiler_session(source, session, preferred_run)
            if observed is None:
                session = None
            if observed and observed != session:
                replacement = read_compiler_plan(source, observed)
                session = None
                if replacement is not None:
                    inventory = check_inputs(ROOT, source, replacement, inventory=inventory)
                    plan, session, preferred_run = replacement, observed, observed["run"]
                    write(directory / "module-plan.json", plan)
                    print(f"Following compiler {preferred_run}/{session['attempt']} at {source}.", flush=True)
            next_session_check = time.monotonic() + 120
        if session is None:
            return None
        return prepare(ROOT, source, plan, free, reports, session["run"], session["attempt"], compiler_remote=compiler,
                       inventory=inventory, exclude=excluded)

    def stage(execution, name):
        write(directory / "report-plan.json", execution)
        return upload(directory, name)

    supervise(Dispatch(), source, maximum, discover, stage, published)


if __name__ == "__main__":
    if sys.argv[1:] == ["coordinate"]:
        coordinate()
    elif sys.argv[1:] == ["verify"]:
        sha = verify_worker(common.GitHubAPI(REPOSITORY), os.environ)
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            print("workflow_sha=" + sha, file=stream)
    else:
        raise SystemExit("expected 'coordinate' or 'verify'")
