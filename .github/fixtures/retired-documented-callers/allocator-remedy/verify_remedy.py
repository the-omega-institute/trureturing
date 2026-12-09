"""Read the suggested cleanup command from the real low-space admission diagnostic."""
import json
import os
from pathlib import Path
import platform
import shlex
import subprocess

PROFILES = ("Meta/worktree-allocator/admission/mise.toml", "Meta/worktree-allocator/admission/source/mise.toml")
EXPECTED = ["make", "clean-all", "FORCE=1"]


def parse(text):
    line, = [row.removeprefix("WORKTREE_LOW_DISK ") for row in text.splitlines()
             if row.startswith("WORKTREE_LOW_DISK ")]
    report, end = json.JSONDecoder().raw_decode(line)
    prefix = "; need at least 5% available space; run "
    suffix = " or explicitly pass ALLOW_LOW_DISK=1"
    message = line[end:]
    assert message.startswith(prefix) and message.endswith(suffix)
    command = shlex.split(message[len(prefix):-len(suffix)])
    assert command == EXPECTED
    assert report["available_bytes"] * 100 < report["total_bytes"] * 5
    assert 0 <= report["available_percent"] < 5 and report["overridden"] is False
    return report, command


def admission(repo, output, env):
    point = Path(json.loads((output.parent / "low-volume.json").read_text()))
    assert os.path.ismount(point) and not (repo / "tools").exists()
    dest = point / "unallocated"
    assert not dest.exists()
    assert all((repo/path).is_file() and (repo/path).read_bytes() ==
               subprocess.check_output(["git","-C",repo,"show","HEAD:"+path]) for path in PROFILES)
    profile, tool = ((PROFILES[1], "cargo:chrono-harness/chrono-harness-worktree")
                     if platform.system()=="Linux" and platform.machine()=="aarch64"
                     else (PROFILES[0], "http:chrono-worktree"))
    subprocess.run(["mise","-C",str(Path(profile).parent),"install",tool],cwd=repo,env=env,check=True)
    before = subprocess.check_output(["git","-C",repo,"worktree","list","--porcelain"])
    queue = repo / ".git/worktree-maintenance/requests"
    initial = set(queue.glob("*"))
    args = ["make","--no-print-directory","worktree","WORKTREE_ALLOCATOR=legacy","KIND=governance",
            "NAME=fixture","BASE=HEAD","DEST="+str(dest)]
    result = subprocess.run(args,cwd=repo,env=env,capture_output=True)
    (output/"allocation.stdout").write_bytes(result.stdout)
    (output/"allocation.stderr").write_bytes(result.stderr)
    assert result.returncode == 2 and b"Error 73" in result.stderr, result.stderr[-1200:]
    report, command = parse(result.stderr.decode())
    assert report["path"] == str(dest) and report["measured_path"] == str(point)
    assert before == subprocess.check_output(["git","-C",repo,"worktree","list","--porcelain"])
    added = set(queue.glob("*")) - initial
    assert len(added) == 1 and not dest.exists()
    record = dict(argv=args, exit=result.returncode, cwd=str(repo), report=report, queued=[p.name for p in added], remedy=command)
    (output/"allocation.json").write_text(json.dumps(record,indent=2)+"\n")
    return command


def verify(payload, output):
    results = {}
    for phase, observed in payload["phases"].items():
        folder = Path(output) / phase
        saved = json.loads((folder/"allocation.json").read_bytes())
        source = (folder/"allocation.stderr").read_text()
        report, command = parse(source)
        assert "Error 73" in source and saved["report"] == report and saved["remedy"] == command
        assert saved["exit"] == 2 and saved["cwd"] == str(Path(observed["fixture"])/"host")
        assert saved["argv"][-1] == "DEST="+report["path"] and len(saved["queued"]) == 1
        for case in ("execute","repeat"):
            invocation = json.loads((folder/(case+".json")).read_bytes())
            assert invocation["command"][:len(command)] == command and invocation["exit"] == 0
        results[phase] = {"remedy":command,"allocation_exit":2,"requests":1}
    assert set(results) == {"selected","withdrawn","artifact-withdrawn","restored"}
    return results
