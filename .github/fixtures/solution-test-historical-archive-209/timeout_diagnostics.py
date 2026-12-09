"""Record the timed-out Make process and its descendants before terminating the group."""
from pathlib import Path
import platform
import re
import subprocess


def record(out, root):
    try:
        sample = subprocess.run(
            ['ps', '-axo', 'pid=,ppid=,pgid=,etime=,pcpu=,state=,comm='],
            check=True, capture_output=True, text=True, timeout=10,
        )
        children = {}
        for line in sample.stdout.splitlines():
            pid, ppid, *fields = line.strip().split(None, 6)
            children.setdefault(int(ppid), []).append((int(pid), fields, line))
        depth = {root: 0}
        queue = [root]
        rows = []
        candidates = []
        for pid in queue:
            for child, fields, line in children.get(pid, []):
                if child in depth:
                    continue
                depth[child] = depth[pid] + 1
                queue.append(child)
                rows.append(line)
                name = Path(fields[-1]).name
                if name in ('dotnet', 'testhost', 'git'):
                    candidates.append((depth[child], child))
        root_row = next((line for child_rows in children.values() for child, _, line in child_rows if child == root), '')
        (out/'processes-at-timeout.txt').write_text('\n'.join(['PID PPID PGID ELAPSED CPU STATE COMMAND',root_row,*rows])+'\n')
        if platform.system() == 'Darwin':
            for _, pid in sorted(candidates, reverse=True)[:4]:
                captured = subprocess.run(
                    ['/usr/bin/sample', str(pid), '2', '-mayDie', '-file', '/dev/stdout'],
                    capture_output=True, text=True, errors='replace', timeout=15,
                )
                # The native call graph contains thread stacks and frame symbols. Retain
                # this section only, omitting invocation arguments and loaded image paths.
                stack = re.search(r'(?ms)^Call graph:.*?(?=^Total number in stack|^Sort by top of stack|^Binary Images:|\Z)',captured.stdout)
                if stack:
                    (out/f'native-stack-{pid}.txt').write_text(stack.group()+'\n')
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        (out/'timeout-diagnostic-error.txt').write_text(type(error).__name__+'\n')
