#!/usr/bin/env bash
set -euo pipefail

compile=0
report=0
case "${1:-}" in
  --compile) compile=1; shift ;;
  --report) report=1; shift ;;
esac

# Print live readings so a runner shutdown retains the last available sample.
python3 -u - "$compile" "$report" "$$" <<'PY' &
from pathlib import Path
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

def read(path):
    try:
        return path.read_text().strip()
    except OSError:
        return ""


def lean_module(process, workspace):
    try:
        if (process / "exe").readlink().name != "lean":
            return None
        cwd = (process / "cwd").resolve(strict=True)
        argv = (process / "cmdline").read_bytes().split(b"\0")[1:]
        sources = set()
        for argument in argv:
            if argument.startswith(b"-") or not argument.endswith(b".lean"):
                continue
            source = (cwd / os.fsdecode(argument)).resolve(strict=True)
            if not source.is_file() or not source.is_relative_to(workspace):
                continue
            path = source.relative_to(workspace).with_suffix("")
            if path.parts[:2] in {("tools", "lean-inspector"), ("tools", "lean-inspector-reg"),
                                  ("tools", "lean-inspector-interface")}:
                path = Path(*path.parts[2:])
            elif path.parts[0] not in {"D5", "Reg", "Trureturing"}:
                continue
            if path.name != "lakefile" and all(part.isidentifier() for part in path.parts):
                sources.add(".".join(path.parts))
        return sources.pop() if len(sources) == 1 else None
    except (OSError, RuntimeError, ValueError):
        return None


def largest_processes():
    try:
        output = subprocess.check_output(["ps", "-eo", "pid=,rss=,comm=", "--sort=-rss"],
                                         stderr=subprocess.DEVNULL, text=True, errors="replace", timeout=3)
        processes = []
        for line in output.splitlines()[:5]:
            pid, rss, name = line.split(None, 2)
            process = {"pid": int(pid), "comm": name, "rss_KiB": int(rss)}
            if name == "lean" and (module := lean_module(Path("/proc") / pid, Path.cwd().resolve())):
                process["module"] = module
            processes.append(process)
        return processes
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


def report_phase(pid, started_ns):
    try:
        args = (Path("/proc") / str(pid) / "cmdline").read_bytes().split(b"\0")
        producers = {b"scoped.py", b"trureturing-lean-report"}
        if re.fullmatch(rb"python(?:[0-9]+(?:\.[0-9]+)*)?", args[0].rsplit(b"/", 1)[-1]):
            args = args[2:] if args[1:2] == [b"-B"] else args[1:]
        if len(args) < 2 or args[0].rsplit(b"/", 1)[-1] not in producers or args[1] != b"produce":
            return None
        report = Path(os.fsdecode(args[args.index(b"--report") + 1]))
        batch = report.parent
        if not (report.name == "scoped-lean-report.json" and batch.name.isdecimal()
                and batch.parent.name.startswith("ci-pr-lean-")
                and batch.parent.parent == Path(tempfile.gettempdir())):
            return None
        phases = Path(str(report) + ".logs") / "native-phases.jsonl"
        with phases.open("rb") as stream:
            stat = os.fstat(stream.fileno())
            if stat.st_mtime_ns < started_ns:
                return None
            offset = max(0, stat.st_size - 4096)
            starts_mid_line = False
            if offset:
                stream.seek(offset - 1)
                starts_mid_line = stream.read(1) != b"\n"
            lines = stream.read(4096).split(b"\n")
        # Exclude any leading fragment and trailing unterminated row.
        for line in reversed(lines[int(starts_mid_line):-1]):
            try:
                row = json.loads(line)
            except ValueError:
                continue
            if isinstance(row, dict) and isinstance(row.get("phase"), str):
                return {key: row[key][:256] for key in ("phase", "boundary", "module", "operation")
                        if isinstance(row.get(key), str)}
    except (OSError, ValueError, IndexError):
        pass
    return None


def report_resources(root_pid, cgroup, started_ns):
    sample = {}
    for line in read(cgroup / "cpu.stat").splitlines():
        if line.startswith("usage_usec "):
            _, usage = line.split(" ", 1)
            if usage.isdecimal():
                sample["cgroup_cpu_usec"] = int(usage)
            break
    try:
        table = subprocess.check_output(["ps", "-eo", "pid=,ppid=,rss=,cputimes=,comm="],
                                        stderr=subprocess.DEVNULL, text=True, errors="replace", timeout=3)
        children = {}
        for line in table.splitlines():
            pid, parent, rss, cpu, name = line.split(None, 4)
            children.setdefault(int(parent), []).append((int(rss), int(pid), int(cpu), name))
        pending = [root_pid]
        seen = {root_pid, os.getpid()}
        processes = []
        while pending:
            for process in children.get(pending.pop(), ()):
                _, pid, _, _ = process
                if pid in seen:
                    continue
                seen.add(pid)
                pending.append(pid)
                processes.append(process)
        sample["report_processes"] = [
            dict(pid=pid, comm=name, rss_KiB=rss, cpu_seconds=cpu)
            for rss, pid, cpu, name in sorted(processes, reverse=True)[:4]
        ]
        for _, pid, _, name in processes:
            # Linux can expose the interpreter or a truncated script name here.
            if name.startswith(("python", "trureturing-lea")) and (phase := report_phase(pid, started_ns)):
                sample["native_phase"] = phase
                break
    except (OSError, ValueError, subprocess.SubprocessError):
        pass
    return sample


compiling = sys.argv[1] == "1"
reporting = sys.argv[2] == "1"
root_pid = int(sys.argv[3])
started_ns = time.time_ns()
cgroup = Path("/sys/fs/cgroup")
if reporting:
    for line in read(Path("/proc/self/cgroup")).splitlines():
        if line.startswith("0::/"):
            cgroup = cgroup / line.removeprefix("0::/")
            break
while True:
    disk = shutil.disk_usage(".")
    cpus = len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count()
    reading = {"unix_seconds": int(time.time()), "disk_available_bytes": disk.free,
               "disk_total_bytes": disk.total, "cpus": cpus}
    for line in read(Path("/proc/meminfo")).splitlines():
        field, _, value = line.partition(":")
        if field in {"MemTotal", "MemAvailable"} and value.split() and value.split()[0].isdigit():
            reading[field + "_KiB"] = int(value.split()[0])
    for field in ("memory.current", "memory.max", "memory.events"):
        value = read(cgroup / field)
        if value:
            reading[field] = value
    for line in read(Path("/proc/vmstat")).splitlines():
        fields = line.split()
        if len(fields) == 2 and fields[0] == "oom_kill" and fields[1].isdigit():
            reading["oom_kill"] = int(fields[1])
            break
    pressure = read(Path("/proc/pressure/memory"))
    if pressure:
        reading["memory_pressure"] = pressure
    available = reading.get("MemAvailable_KiB")
    headroom = 4 * 1024**3
    tight = disk.free <= headroom or (available is not None and available * 1024 <= headroom)
    limit, current = reading.get("memory.max", ""), reading.get("memory.current", "")
    if limit.isdigit() and current.isdigit() and int(limit) - int(current) <= headroom:
        tight = True
    if compiling or tight:
        processes = largest_processes()
        if processes is not None:
            reading["largest_processes"] = processes
    if reporting:
        reading.update(report_resources(root_pid, cgroup, started_ns))
    reading["next_sample_seconds"] = 10 if tight else 30 if reporting else 60
    print("LEAN_RUNNER_RESOURCES " + json.dumps(reading), flush=True)
    time.sleep(reading["next_sample_seconds"])
PY
sampler=$!
finish() {
  kill "$sampler" 2>/dev/null || true
  wait "$sampler" 2>/dev/null || true
}
trap finish EXIT
"$@"
