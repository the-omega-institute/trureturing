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
from datetime import datetime, timedelta, timezone

from report_progress_stats import artifact_prefix as artifact_name, artifact_stats, with_stats

common = import_module("compiler-release-coordinator")
REPOSITORY = "the-omega-institute/trureturing"
WORKFLOW = "report-release-publish.yml"
WORKER = re.compile(r"Report worker ([1-9][0-9]*)/([1-9][0-9]*) (backlog|current)/([1-9][0-9]*)/(0|[1-9][0-9]*)")
POLL = 30


def title(args):
    return "Report worker {owner_run}/{owner_attempt} {phase}/{batch}/{lane}".format(**args)


def timestamp_us(value):
    return (datetime.fromisoformat(value) - datetime(1970, 1, 1, tzinfo=timezone.utc)) // timedelta(microseconds=1)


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
    # The initial verifier runs before checkout and installation. Reuse and
    # publication recheck the same observations with the protected runtime.
    runtime = env.get("TRURETURING_REPORT_WORKER_OWNER")
    if runtime:
        from restore_report_progress import _archive_checks
        reader = _archive_checks(runtime)
        identity = [int(args["owner_run"]), int(args["owner_attempt"]), args["phase"],
                    int(args["batch"]), env.get("SOURCE"), parent]
        if reader("report-worker-owner", [*identity, None, None]) != "parent":
            raise ValueError("dispatch owner is not the active exclusive report publisher")
    elif (parent.get("path") != ".github/workflows/" + WORKFLOW or parent["status"] != "in_progress"
            or parent["id"] != int(args["owner_run"]) or parent["run_attempt"] != int(args["owner_attempt"])
            or parent["repository"]["full_name"] != REPOSITORY or parent["head_repository"]["full_name"] != REPOSITORY
            or parent["head_branch"] != "dev" or not re.fullmatch("[0-9a-f]{40}", parent["head_sha"])
            or not (parent["event"] in ("schedule", "workflow_run") or (parent["event"] == "workflow_dispatch"
                    and parent["actor"]["login"] == parent["triggering_actor"]["login"] == "loning"))):
        raise ValueError("dispatch owner is not the active exclusive report publisher")
    artifact = api.json(f"actions/artifacts/{common.positive(env['ARTIFACT'])}")
    owner = artifact["workflow_run"]
    prefix, source, _ = artifact_stats(artifact["name"])
    if runtime:
        assignment = [prefix, source, artifact["expired"], owner["id"], owner["head_sha"],
                      artifact["digest"], timestamp_us(artifact["created_at"])]
        if reader("report-worker-owner", [*identity, assignment, None]) != "artifact":
            raise ValueError("batch artifact does not belong to the active report owner")
    elif ((source is not None and source != env.get("SOURCE")) or prefix != artifact_name(args["phase"], args["owner_attempt"], args["batch"])
            or artifact["expired"] or owner["id"] != parent["id"] or owner["head_sha"] != parent["head_sha"]
            or not re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"])):
        raise ValueError("batch artifact does not belong to the active report owner")
    if not runtime:
        prefix = f"{REPOSITORY}/.github/workflows/ci-lean-report-source.yml@"
        helpers = [r["sha"] for r in parent["referenced_workflows"] if r["path"] == prefix + r["sha"]
                   and r["ref"] == "refs/heads/dev" and re.fullmatch("[0-9a-f]{40}", r["sha"])]
    jobs = api.json(f"actions/runs/{parent['id']}/attempts/{parent['run_attempt']}/jobs?per_page=100", pages=True)
    if runtime:
        rows = [[job["name"], job["run_id"], job["run_attempt"], job["status"],
                 timestamp_us(job["started_at"]) if job.get("started_at") else None]
                for page in jobs for job in page["jobs"]]
        sha = reader("report-worker-owner", [*identity, assignment, rows])
        if not isinstance(sha, str) or not re.fullmatch(r"[0-9a-f]{40}", sha):
            raise ValueError("report batch lacks its active phase coordinator or protected workflow revision")
        return sha
    owners = [job for page in jobs for job in page["jobs"] if job["name"].removeprefix("writer / ") == args["phase"] + " / coordinate"
              and job["run_id"] == parent["id"] and job["run_attempt"] == parent["run_attempt"]
              and job["status"] == "in_progress"
              and datetime.fromisoformat(job["started_at"]) <= datetime.fromisoformat(artifact["created_at"])]
    if len(owners) != 1 or len(set(helpers)) != 1:
        raise ValueError("report batch lacks its active phase coordinator or protected workflow revision")
    return helpers[0]


def _observation(request):
    reader = os.environ["TRURETURING_REPORT_SESSION"]
    if not os.path.isabs(reader):
        return None
    result = subprocess.run([reader, "report-observation-retry"], input=json.dumps(request),
                            text=True, capture_output=True, check=True)
    return json.loads(result.stdout)


def _quota_observation(delay):
    def signed(value):
        if isinstance(value, (int, float)) and -(1 << 63) <= value < 1 << 63 and int(value) == value:
            return int(value)
        return None

    # Paginated gh responses omit headers. Read the reset time with the same installation token.
    remaining = reset = None
    try:
        quota = json.loads(subprocess.check_output(["gh", "api", "rate_limit", "--jq", ".resources.core"],
                                                   timeout=30))
        if isinstance(quota, dict):
            remaining = signed(quota.get("remaining"))
            value = quota.get("reset")
            if isinstance(value, (int, float, str)):
                reset = signed(int(value))
    except (OSError, subprocess.SubprocessError, TypeError, ValueError, OverflowError, RecursionError):
        pass
    now = int(time.time())
    if not 0 <= now < 1 << 64:
        return None
    match _observation(["quota", delay, remaining, reset, now]):
        case [wait, following] if (type(wait) is int and 0 < wait <= 1 << 63
                                   and type(following) is int and following in (120, 240, 480, 900)):
            return wait, following
    return None


def retry_observation(operation, *args, rate_limits_only=False, **options):
    delay = 60
    transient_attempt = 0
    while True:
        try:
            return operation(*args, **options)
        except (RuntimeError, subprocess.CalledProcessError) as error:
            try:
                mode = "reconcile" if rate_limits_only else "read"
                stderr = getattr(error, "stderr", "")
                diagnostic = (stderr or "") if rate_limits_only else str(stderr)
                match _observation([mode, str(error), diagnostic, transient_attempt]):
                    case "quota":
                        if timing := _quota_observation(delay):
                            wait, delay = timing
                            print(f"GitHub rate limit during {operation.__name__}. Resuming in {wait}s.", flush=True)
                            time.sleep(wait)
                            continue
                    case ["transient", wait] if (not rate_limits_only and transient_attempt < 5
                                                  and type(wait) is int and wait in (5, 10, 20, 40, 80)):
                        transient_attempt += 1
                        print(f"GitHub read interrupted during {operation.__name__}. Retrying in {wait}s.", flush=True)
                        time.sleep(wait)
                        continue
            except (OSError, subprocess.SubprocessError, KeyError, TypeError, ValueError, OverflowError, RuntimeError):
                pass
            # A failed reader or an unexpected reply cannot authorize another operation.
            raise


class Dispatch(common.GitHubAPI):
    dispatch_profile = Path("report-workflow/Meta/publisher-dispatch")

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

    def dispatch(self, batch, lane, artifact, source, parent, modules, reader) -> int | str:
        args = dict(owner_run=self.parent, owner_attempt=self.attempt, phase=self.phase, batch=str(batch),
                    lane=str(lane), artifact=str(artifact), source=source, compiler_run=str(parent[0]),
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
        # Reconcile just this reservation. The supervisor handles completion and cooldown.
        pending = {worker: (modules, since)}
        for delay in (1, 4, 10, 20, 40):
            time.sleep(delay)
            rows = worker_observations(self, {}, pending)
            state = worker_state(reader, 1, False, {}, pending, {}, rows)
            if worker not in state["pending"]:
                return state["confirmed"][worker]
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


def check_dispatch(reader, free, occupied, lanes):
    result = reader("report-dispatch", [free, sorted(occupied), [lane["modules"] for lane in lanes]])
    if result == "capacity":
        raise ValueError("report planner exceeded available worker slots")
    if result != "admit":
        raise ValueError("empty or overlapping report batch")


def worker_observations(dispatch, active, pending):
    if not active and not pending:
        return []
    since = min(start for _, start in (*active.values(), *pending.values()))
    rows = [row for row in dispatch.children(since=since)
            if row["id"] in active or row["display_title"] in pending]
    seen = {row["id"] for row in rows}
    for identifier in active:
        if identifier not in seen:
            row = retry_observation(dispatch.json, f"actions/runs/{identifier}")
            rows.append(dict(row, id=identifier, display_title=""))
    return [[row["id"], row["display_title"], (row["conclusion"] or "") if row["status"] == "completed" else None]
            for row in rows]


def worker_state(reader, maximum, published, active, pending, cooldown, observations):
    state = reader("report-workers", [maximum, published, time.monotonic_ns(),
                                      list(active.items()), pending, cooldown, observations])
    if not isinstance(state, dict):
        raise ValueError("invalid report worker observations")
    return state


def supervise(dispatch, source, maximum, discover, stage, published):
    from restore_report_progress import _archive_checks
    reader = _archive_checks(os.environ["TRURETURING_REPORT_DISPATCH"])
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
        observations = worker_observations(dispatch, active, unconfirmed)
        compiler_published = compiler_published or retry_observation(published)
        state = worker_state(reader, maximum, compiler_published, active, unconfirmed, cooldown, observations)
        active, unconfirmed, cooldown = dict(state["active"]), state["pending"], state["cooldown"]
        for worker, identifier in state["confirmed"].items():
            print(f"Confirmed {worker} as run {identifier}.", flush=True)
        for identifier, conclusion in state["completed"]:
            print(f"Report worker {identifier}: {conclusion}; rechecking published modules.", flush=True)
        if state["done"]:
            if unconfirmed:
                print(f"Leaving {len(unconfirmed)} unconfirmed assignments to the final publisher.", flush=True)
            print("Pinned compiler index published. Ready to complete and publish the report index.", flush=True)
            return
        if free := state["free"]:
            occupied = set(state["occupied"])
            execution = retry_observation(discover, free, occupied)
            lanes = execution["lanes"] if execution else []
            if lanes:
                check_dispatch(reader, free, occupied, lanes)
                batch, artifact = stage_batch(dispatch, execution, stage, batch)
                start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 120))
                for i, lane in enumerate(lanes):
                    owner = execution["parent"]
                    identifier = dispatch.dispatch(batch, i, artifact, source, (owner["run"], owner["attempt"]),
                                                   lane["modules"], reader)
                    assignment = lane["modules"], start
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


def compiler_observation(command, source, request=None):
    reader = os.environ["TRURETURING_REPORT_COMPILER"]
    result = subprocess.run([reader, command, source], text=True, capture_output=True,
                            input=json.dumps(request) if request is not None else "")
    if result.returncode:
        raise RuntimeError(f"{command} failed at {source} (exit {result.returncode}): {result.stderr.strip()}")
    return json.loads(result.stdout)


def coordinate():
    from report_progress import ROOT, Remote, ReportCompilerInputs, check_inputs, prepare, publisher, write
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
        result = compiler_observation("compiler-published", source)
        if type(result) is not bool:
            raise ValueError("invalid compiler publication response")
        return result

    def discover(free, excluded):
        nonlocal preferred_run, session, plan, inventory, next_session_check
        if time.monotonic() >= next_session_check:
            result = compiler_observation("follow-compiler-plan", source,
                                          {"preferred_run": preferred_run, "session": session})
            if result["state"] == "wait":
                session = None
            elif result["state"] == "replace":
                session = None
                replacement = result["plan"]
                inventory = check_inputs(ROOT, source, replacement, inventory=inventory)
                plan, session = replacement, result["session"]
                preferred_run = session["run"]
                write(directory / "module-plan.json", plan)
                print(f"Following compiler {preferred_run}/{session['attempt']} at {source}.", flush=True)
            elif result["state"] != "reuse" or session is None:
                raise ValueError("invalid compiler plan response")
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
