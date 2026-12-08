"""Replay the public report entry with the same Blueprint content in three revisions."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
base=os.environ['TEST_HOST_BASE']
head=os.environ['TEST_HOST_CANDIDATE']
fallback=os.environ['TEST_HOST_ROLLBACK']
stage=os.environ['TOOLS_PR']
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
documents=['Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs']
if stage=='155':
    documents.extend(['Blueprint/D5/S3/Analytic/PowerSeries/DottieInverseSeries.scribe.cs',
                      'Blueprint/D5/S3/Analytic/PowerSeries/ScalarComposition.scribe.cs'])
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def run(*cmd,**kw):return subprocess.run(cmd,check=True,**kw)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def select():
    assert git('rev-parse','HEAD')==head and git('rev-parse','HEAD^')==base
    run('make','install-tools')
    run('make','-C','tools','dotnet','DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj')
    paths=out/'paths';paths.write_bytes(b''.join(p.encode()+b'\0' for p in documents))
    plan=out/'scope.json'
    if Path('Meta/hosted-lean-cache-scope/mise.toml').is_file():
        env=os.environ | {'MISE_ACTIVATE_AGGRESSIVE':'1'}
        with plan.open('wb') as f:
            run('mise','-C','Meta/ci-unit-definition','exec','http:trureturing-scribe-lean-inputs','--','/usr/bin/env','-C',root,
                'trureturing-scribe','lean-inputs','--affected','--paths-from',paths,'--base',base,stdout=f,env=env)
        with (out/'cache-targets.txt').open('wb') as f:
            run('mise','-C','Meta/hosted-lean-cache-scope','exec','http:trureturing-compiled-judge-runtime','--','/usr/bin/env','-C',root,
                'trureturing-compiled-judge-runtime','cache-scope',root,plan,stdout=f,env=env)
    else:
        run(sys.executable,'tools/scripts/workflow/ci_pr_lean.py',paths,'--base',base,'--write-plan',plan)
        with (out/'cache-targets.txt').open('wb') as f:
            run(sys.executable,'tools/scripts/workflow/ci_pr_lean.py',paths,'--cache-targets','--read-plan',plan,stdout=f)
    scope=json.loads(plan.read_bytes())
    assert set(documents)<=set(scope['paths']) and scope['targets']
    assert (out/'cache-targets.txt').stat().st_size>0
import textwrap
import tomllib


def hosted_script():
    workflow = (root / ".github/workflows/ci-current.yml").read_text()
    step = workflow.split("      - id: pr_lean\n", 1)[1].split("\n      - ", 1)[0]
    return textwrap.dedent(step.split("        run: |\n", 1)[1]).rstrip("\n") + "\n"


def exercise():
    actual_mise = shutil.which("mise")
    assert actual_mise
    observer = out / "traced-bin"
    observer.mkdir(exist_ok=True)
    shim = observer / "mise"
    shim.write_text(
        "#!" + sys.executable + "\nimport json, os, sys\n"
        "if '--report-batches' in sys.argv[1:]:\n"
        "    with open(os.environ['BATCH_CALLS'], 'a') as stream:\n"
        "        print(json.dumps(sys.argv[1:]), file=stream)\n"
        f"os.execv({actual_mise!r}, [{actual_mise!r}, *sys.argv[1:]])\n")
    shim.chmod(0o755)
    inputs = {name: (root / name).read_bytes() for name in documents}
    canonical_plan = json.loads((out / "scope.json").read_bytes())
    all_rows = []
    assert sorted(canonical_plan["paths"]) == sorted(documents)
    assert len(canonical_plan["targets"]) == 21 and canonical_plan["programs"] == []
    profiles = ["Meta/hosted-plan-runner/mise.toml", "Meta/local-gate/mise.toml"]
    plan_path = Path(os.environ["RUNNER_TEMP"]) / "current-lean-plan.json"
    for mode, rev in [("original",base),("candidate",head),("rollback",fallback),("restored",head)]:
        run("git", "switch", "--quiet", "--detach", rev)
        assert not git("status", "--porcelain")
        assert all((root / name).read_bytes() == data for name,data in inputs.items())
        run("make", "install-tools")
        result = {}
        try:
            for name, data in inputs.items():
                (root / name).write_bytes(data + b"\n")
            assert set(git("diff", "--name-only").splitlines()) == set(inputs)
            env = dict(os.environ, MISE_ACTIVATE_AGGRESSIVE="1", CI_BASE=rev, GITHUB_WORKSPACE=str(root),
                       CI_CHANGED_PATHS_FILE=str(out / "paths"), PATH=str(observer) + os.pathsep + os.environ["PATH"],
                       STRATALINT_RUNNER_DIAGNOSTICS="false", STRATALINT_CI_COMPUTE_BUDGET=str(out/(mode+"-budget")))
            step = out / (mode + "-pr-lean.sh")
            step.write_text(hosted_script())
            plan_path.write_bytes((out / "scope.json").read_bytes())
            checker = tomllib.loads(Path(profiles[0]).read_text())["tools"]["http:trureturing-ci-check"]
            checker_exe = Path(subprocess.check_output(
                [actual_mise, "-q", "-C", "Meta/hosted-plan-runner", "exec", "http:trureturing-ci-check",
                 "--", "/usr/bin/which", checker["bin"]], env=env, text=True).strip()).resolve(strict=True)
            planner_profile = Path("Meta/scoped-report-batches/mise.toml")
            selected = mode in ("candidate", "restored")
            assert planner_profile.exists() == selected
            planner = tomllib.loads(planner_profile.read_text())["tools"]["http:trureturing-scoped-report"]["version"] if selected else None
            run(actual_mise, "-C", "Meta/ci-unit-definition", "exec", "http:chrono-ci", "--",
                "chrono-ci", "budget-seconds", "restore", env["STRATALINT_CI_COMPUTE_BUDGET"],
                "7200", "7200.0", env=env)
            for entry, args in [
                ("make", ["make", "test", "BASE=HEAD"]),
                ("current", ["bash", "-eo", "pipefail", str(step)])
            ]:
                calls_file = out/(mode+"-"+entry+"-calls.jsonl")
                calls_file.unlink(missing_ok=True)
                env["BATCH_CALLS"] = str(calls_file)
                stdout = out/(mode+"-"+entry+".stdout")
                stderr = out/(mode+"-"+entry+".stderr")
                with stdout.open("wb") as of, stderr.open("wb") as ef:
                    code = subprocess.run(args, env=env, stdout=of, stderr=ef).returncode
                if code:
                    print(stdout.read_text(errors="replace")[-2800:], stderr.read_text(errors="replace")[-2800:], flush=True)
                    raise RuntimeError((mode,entry,code))
                lines = stdout.read_bytes().splitlines()
                plans = [line.decode() for line in lines if line.startswith(b"CI_PR_LEAN ")]
                expected = f"CI_PR_LEAN report_targets={len(canonical_plan['targets'])} program_targets={len(canonical_plan['programs'])}"
                assert plans == [expected], (entry,plans)
                stages = [json.loads(line.split(b" ",1)[1]) for line in lines if line.startswith(b"LEAN_INSPECTOR_STAGE ")]
                phases = [[s["phase"],s["status"]] for s in stages]
                assert phases == [["prepare","passed"],["report","passed"]], (entry,phases)
                outcomes = [json.loads(line) for line in lines if line.startswith(b"{") and b'"executed"' in line]
                assert outcomes, entry
                admissions = [sha(json.dumps(x,sort_keys=True,separators=(",",":")).encode()) for x in outcomes]
                calls = [json.loads(line) for line in calls_file.read_text().splitlines()] if calls_file.is_file() else []
                expected_calls = [["-C","Meta/scoped-report-batches","exec","http:trureturing-scoped-report",
                                   "--","trureturing-scoped-report","--report-batches"]]
                assert calls == (expected_calls if entry=="current" and selected else []), (entry,mode,calls)
                result[entry] = dict(plans=plans,phases=phases,admission=admissions,delegations=calls)
                if entry == "current":
                    commands = [json.loads(line.split(b" ",1)[1]) for line in lines if line.startswith(b"CI_COMMAND ")]
                    argv, = [c["argv"] for c in commands if c["check"] == "pr-lean"]
                    assert Path(argv[0]).samefile(checker_exe) and argv[1:3] == ["read-lean-plan", env["CI_CHANGED_PATHS_FILE"]], argv
                    assert argv[argv.index("--read-plan")+1] == str(plan_path) and rev in argv
                    result[entry].update(command=argv, checker=checker["version"], planner=planner,
                                         step_sha256=sha(step.read_bytes()))
                print(mode, entry, expected, admissions, len(calls), flush=True)
            all_rows.append(dict(mode=mode,revision=rev,tools=json.loads(Path("Meta/tools-release.json").read_bytes()),
                                 profiles={p:sha(Path(p).read_bytes()) for p in profiles},entries=result))
        finally:
            for name, data in inputs.items():
                (root/name).write_bytes(data)
    assert all_rows[1]["tools"] == all_rows[2]["tools"] == all_rows[3]["tools"]
    assert all_rows[0]["tools"] != all_rows[1]["tools"]
    for state in all_rows[1:]:
        assert state["profiles"] == all_rows[0]["profiles"]
        for entry in ("make","current"):
            for field in ("plans","phases","admission"):
                assert state["entries"][entry][field] == all_rows[0]["entries"][entry][field], (entry,field,state["mode"])
    (out/"results.json").write_text(json.dumps(all_rows,indent=2)+"\n")

if sys.argv[1] == "select":
    select()
elif sys.argv[1] == "exercise":
    exercise()
else:
    raise SystemExit(2)
