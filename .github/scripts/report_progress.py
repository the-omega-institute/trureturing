"""Bridge historical report-worker run SCRIPT invocations to the owner publisher."""

from contextlib import suppress
import json
import os
from pathlib import Path
import stat
import subprocess
import sys


def extract():
    # The old worker supplies its prebuilt facet reader through the managed package.
    package = Path(os.environ["STRATALINT_LEAN_PRODUCER_DLL"]).parent.parent
    sys.path.insert(0, str(package / "tools/scripts/worktree"))
    import lean_module_shards  # Activates the paired worker's member encoder.
    from lean_generation_facets import materialize
    request = json.load(sys.stdin)
    try:
        materialize(Path.cwd(), request["reports"], set(request["inputs"]), prebuilt=True)
    except subprocess.CalledProcessError as error:
        raise SystemExit(error.returncode)


def launch(args):
    final = args[:1] == ["cache-final-lane"]
    if not final and args[:1] != ["work"]:
        raise SystemExit("unexpected Report worker invocation")
    program = os.environ["TRURETURING_REPORT_PUBLICATION"]
    if (not os.path.isabs(program) or program != os.environ["TRURETURING_REPORT_CACHE"]
            or (not final and program != os.environ["TRURETURING_REPORT_WORKER_OWNER"])):
        raise SystemExit("unbound final Report publisher" if final else "unbound ordinary Report publisher")
    # Historical workers hold the shared lock across exec without naming its fd.
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    guard = (root / "build/tools-releases/install.lock").stat(follow_symlinks=False)
    candidates = []
    for entry in os.listdir("/dev/fd"):
        if entry.isdecimal() and (fd := int(entry)) >= 3:
            with suppress(OSError):  # The listing itself may have just closed.
                if os.get_inheritable(fd) and os.path.samestat(guard, os.fstat(fd)):
                    candidates.append(entry)
    if len(candidates) != 1:
        raise SystemExit("missing or ambiguous Report installation guard")
    os.environ.update(TRURETURING_REPORT_INSTALL_FD=candidates[0],
                      TRURETURING_REPORT_PUBLISH_SCRIPT=str(Path(__file__).resolve()),
                      TRURETURING_REPORT_LEGACY_PYTHON=sys.executable)
    if final:
        plan = Path(os.environ["RUNNER_TEMP"]) / "module-plan.json"
        if args != ["cache-final-lane", "--plan", str(plan), "--lane", os.environ["MODULE_LANE"]]:
            raise SystemExit("changed final Report assignment")
        # The native worker passes a single, already opened plan on stdin.
        fd = os.open(plan, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise SystemExit("expected a regular final Report plan")
        if fd == 0:
            os.set_inheritable(0, True)
        else:
            os.dup2(fd, 0)
            os.close(fd)
        os.execv(program, [program, "report-final-lane"])
    os.execv(program, [program, "report-publish", *args])


if __name__ == "__main__":
    if sys.argv[1:] == ["extract"]:
        extract()
    else:
        launch(sys.argv[1:])
