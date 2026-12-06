"""Qualify and contain scoped-report benchmark requests on hosted ARM workers."""
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time


MOUNT = Path('/sys/fs/cgroup')
LIMITS = ('memory.min', 'memory.low', 'memory.high', 'memory.max', 'memory.swap.high',
          'memory.swap.max', 'pids.max', 'cpu.max', 'cpuset.cpus.effective', 'cpuset.mems.effective')


def counters(path, keys):
    values = dict(row.split() for row in path.read_text().splitlines())
    return {key: int(values[key]) for key in keys if key in values}


def sample(group):
    result = {}
    for name in ('memory.swap.peak', 'memory.swap.current', 'memory.peak'):
        if (group / name).exists():
            result[name] = int((group / name).read_text())
    if (group / 'memory.stat').exists():
        result['memory.stat'] = counters(group / 'memory.stat', ('pswpin', 'pswpout'))
    if (group / 'memory.events').exists():
        result['memory.events'] = counters(group / 'memory.events', ('oom', 'oom_kill'))
    if (group / 'memory.pressure').exists():
        result['memory.pressure'] = {row.split()[0]: int(row.split('total=')[1])
                                     for row in (group / 'memory.pressure').read_text().splitlines()}
    return result


def check_leaf(parent, observer=None):
    group = Path(tempfile.mkdtemp(prefix='report-probe-', dir=parent))
    try:
        if observer and controls(group) != controls(observer):
            raise RuntimeError('observer and request have different resource controls')
        if (group / 'cgroup.procs').read_text().strip():
            raise RuntimeError('new cgroup already contains a process')
        before = sample(group)
        if (len(before.get('memory.stat', {})) != 2 or 'memory.swap.peak' not in before
                or 'memory.peak' not in before or len(before.get('memory.pressure', {})) != 2):
            return {'outcome': 'counters-unavailable', 'before': before}
        if before['memory.swap.peak'] or any(before['memory.stat'].values()):
            raise RuntimeError('new cgroup has recorded swap activity')
        # Move only this child. Allocate after exec so that the fresh pages are charged to the leaf.
        code = 'import time; data = bytearray(1024 * 1024); time.sleep(0.02)'
        result = subprocess.run(['/bin/sh', '-ec', 'echo "$$" > "$1/cgroup.procs"; exec "$2" -I -S -c "$3"',
                                 'report-probe', str(group), sys.executable, code], check=False)
        after = sample(group)
        empty = counters(group / 'cgroup.events', ('populated',)) == {'populated': 0}
        if not empty:
            raise RuntimeError('temporary cgroup still populated')
        if result.returncode:
            return {'outcome': 'child-placement-or-execution-failed', 'exit': result.returncode}
        if after['memory.peak'] <= before['memory.peak']:
            raise RuntimeError('allocated pages were not charged to the child cgroup')
        return {'outcome': 'measured', 'name': group.name, 'inode': group.stat().st_ino, 'before': before, 'after': after,
                'zero_swap': after['memory.swap.peak'] == 0 and not any(after['memory.stat'].values())}
    finally:
        group.rmdir()


def controls(group):
    names = (*LIMITS, 'cpu.max.burst', 'cpu.weight', 'cpu.idle', 'cpu.uclamp.min', 'cpu.uclamp.max',
             'cpuset.cpus.partition', 'io.max', 'io.weight', 'io.latency', 'memory.oom.group',
             'memory.zswap.max', 'memory.zswap.writeback', 'rdma.max', 'misc.max')
    return {k: (group / k).read_text().strip() for k in names if (group / k).exists()}


def service_domain(original, expected_uid, expected_gid, affinity, unit):
    own = next(row[3:] for row in Path('/proc/self/cgroup').read_text().splitlines() if row.startswith('0::'))
    observer = (MOUNT / own.lstrip('/')).resolve(strict=True)
    parent = observer.parent
    if (os.getresuid() != (expected_uid,) * 3 or os.getresgid() != (expected_gid,) * 3 or not expected_uid
            or parent != original.parent / unit or observer.name != 'observer'
            or os.sched_getaffinity(0) != set(map(int, affinity.split(',')))):
        raise ValueError('qualification service identity, parent or affinity mismatch')
    original_settings, actual = controls(original), controls(parent)
    if actual != original_settings:
        print(json.dumps({'original': original_settings, 'service': actual}, sort_keys=True), flush=True)
        raise ValueError('original and transient service have different resource controls')
    (parent / 'cgroup.subtree_control').write_text('+cpuset +cpu +io +memory +pids')
    return parent, observer


def delegated_selftest(original, parent, observer):
    ancestors = {str(p): controls(p) for p in (parent, *parent.parents) if p.is_relative_to(MOUNT)}
    measurements = []
    for _ in range(4):
        evidence = check_leaf(parent, observer)
        if (evidence['outcome'] != 'measured' or not evidence['zero_swap']
                or set(evidence['after']['memory.events']) != {'oom', 'oom_kill'}
                or any(evidence['after']['memory.events'].values())):
            raise ValueError(f'leaf qualification failed: {evidence}')
        measurements.append(evidence)
    if any(controls(Path(p)) != v for p, v in ancestors.items()):
        raise ValueError('parent or ancestor controls changed during qualification')
    return {'original': str(original), 'parent': str(parent), 'observer': str(observer), 'uid': os.getuid(),
            'gid': os.getgid(), 'affinity': sorted(os.sched_getaffinity(0)), 'boot': Path('/proc/sys/kernel/random/boot_id').read_text().strip(),
            'controls': controls(parent), 'observer_controls': controls(observer), 'ancestors': ancestors, 'leaves': measurements}


def run_delegated(original, *, persistent=False):
    if original != MOUNT / 'system.slice/hosted-compute-agent.service':
        raise ValueError('unsupported original runner service')
    uid, gid = os.getuid(), os.getgid()
    if uid == 0 or uid != os.geteuid() or gid != os.getegid():
        raise ValueError('ordinary runner credentials required')
    orig = controls(original)
    tasks = int(orig['pids.max'])
    unit = job_unit() if persistent else f'report-qual-{os.getpid()}.service'
    affinity = ','.join(map(str, sorted(os.sched_getaffinity(0))))
    properties = ['Delegate=cpu cpuset io memory pids', 'DelegateSubgroup=observer', 'TasksMax=' + str(tasks),
                  'AllowedCPUs=' + orig['cpuset.cpus.effective'], 'AllowedMemoryNodes=' + orig['cpuset.mems.effective'],
                  'CPUAffinity=' + affinity.replace(',', ' '),
                  'OOMPolicy=' + ('kill' if orig.get('memory.oom.group') == '1' else 'continue')]
    before = counters(original / 'memory.stat', ('pswpin', 'pswpout'))
    global_before = counters(Path('/proc/vmstat'), ('pswpin', 'pswpout'))
    cmd = ['/usr/bin/sudo', '-n', '/usr/bin/systemd-run', '--system', '--no-ask-password', '--quiet',
           *([] if persistent else ['--wait', '--pipe']), '--collect', '--service-type=exec', '--slice=system.slice',
           '--unit=' + unit, '--uid=' + str(uid), '--gid=' + str(gid), '--expand-environment=no',
           *['--property=' + item for item in properties], '--', '/usr/bin/python3', '-I', '-B',
           str(Path(__file__).resolve()), 'hold' if persistent else 'inside', str(original), str(uid), str(gid), affinity, unit]
    subprocess.run(cmd, check=True)
    if persistent:
        deadline = time.monotonic() + 15
        processes = original.parent / unit / 'observer/cgroup.procs'
        while time.monotonic() < deadline:
            try:
                pids = processes.read_text().split()
                if len(pids) == 1 and Path(f'/proc/{pids[0]}/exe').readlink() == Path('/usr/bin/sleep'):
                    return
            except FileNotFoundError:
                pass
            time.sleep(0.1)
        raise RuntimeError('dedicated benchmark holder did not finish identity and resource checks')
    print(json.dumps({'original_before': before, 'original_after': counters(original/'memory.stat', ('pswpin','pswpout')),
                      'global_before': global_before, 'global_after': counters(Path('/proc/vmstat'), ('pswpin','pswpout'))}))

def job_unit():
    values = [os.environ[key] for key in ('GITHUB_RUN_ID', 'GITHUB_RUN_ATTEMPT', 'SCOPE', 'REPEAT')]
    if not all(re.fullmatch(r'[0-9]{1,20}', value) for value in values):
        raise ValueError('invalid benchmark run identity')
    return 'report-bench-' + '-'.join(values) + '.service'


def run_observer(original, command):
    unit = job_unit()
    parent = original.parent / unit
    if controls(parent) != controls(original):
        raise ValueError('benchmark service controls differ from the runner')
    reader, writer = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(writer)
        if os.read(reader, 1) != b'y':
            os._exit(125)
        os.close(reader)
        try:
            os.execvp(command[0], [*command, '--cgroup-parent', str(parent)])
        except OSError as error:
            print(error, file=sys.stderr, flush=True)
            os._exit(126)
    os.close(reader)
    try:
        try:
            subprocess.run(['/usr/bin/sudo', '-n', '/usr/bin/busctl', '--system', 'call',
                            'org.freedesktop.systemd1', '/org/freedesktop/systemd1', 'org.freedesktop.systemd1.Manager',
                            'AttachProcessesToUnit', 'ssau', unit, '/observer', '1', str(pid)], check=True)
            expected = '0::/' + str((parent / 'observer').relative_to(MOUNT))
            if Path(f'/proc/{pid}/cgroup').read_text().strip() != expected:
                raise ValueError('ordinary observer entered a different cgroup')
            os.write(writer, b'y')
        finally:
            os.close(writer)
    finally:
        _, status = os.waitpid(pid, 0)
    if status:
        code = os.waitstatus_to_exitcode(status)
        sys.exit(code if code >= 0 else 128 - code)


def smoke_trial(driver_path, area, cgroup_parent, evidence):
    import runpy
    sys.path.insert(0, str(driver_path.parent))
    bench = runpy.run_path(str(driver_path))
    bench['pinned'](218)
    if platform.machine() != 'aarch64' or os.environ['RUNNER_ARCH'] != 'ARM64':
        raise ValueError('smoke requires the fixed ARM host')
    evidence.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=area) as temp:
        launcher = Path(temp) / 'cgroup-launch'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', driver_path.with_name('cgroup_launch.c'),
                        '-o', launcher], check=True)
        drivers = [('historical', 1)] if bench['historical']() else bench['CONFIGS']
        for driver, workers in drivers:
            bench['trial'](area, 218, 0, 'local', driver, workers, evidence, cgroup_parent, launcher)
    if bench['historical']():
        import request_cgroup
        rows = [json.loads(path.read_bytes()) for path in evidence.glob('*.json')]
        if evidence == Path(os.environ['RUNNER_TEMP']) / 'original-results':
            if len(rows) != 1 or (rows[0]['driver'], rows[0]['workers']) != ('historical', 1):
                raise ValueError('incomplete original historical smoke')
            request_cgroup.validate_set(rows)
            return
        if {(row['driver'], row['workers']) for row in rows} != {('historical', 1), *bench['CONFIGS']} or len(rows) != 4:
            raise ValueError('incomplete four-path smoke')
        request_cgroup.validate_set(rows)
        for key in ('consumers', 'verdicts', 'snapshot', 'run', 'integration', 'image', 'input_scope_hash',
                    'compiled_sha256', 'semantic_origins_sha256', 'source_inputs_sha256'):
            if any(row[key] != rows[0][key] for row in rows):
                raise ValueError(f'different {key} in paired smoke')
        for suffix in ('', '.sha256', '.materials.zip', '.input.attestation'):
            if len({row['outputs'][suffix] for row in rows}) != 1:
                raise ValueError('original/candidate report differs: ' + suffix)
        direct = [row for row in rows if row['driver'] != 'historical']
        if any(row['outputs'] != direct[0]['outputs'] for row in direct):
            raise ValueError('candidate report provenance differs between drivers')
        print('Four local requests validated under the same delegated service', flush=True)


def main():
    if os.geteuid() == 0:
        raise RuntimeError('qualification requires the ordinary runner user')
    location = next((row[3:] for row in Path('/proc/self/cgroup').read_text().splitlines()
                     if row.startswith('0::')), None)
    if location is None:
        if len(sys.argv) > 1 or os.environ.get('PROBE_SUITE') == 'delegated-resource-probe':
            raise RuntimeError('delegated measurement requires a unified cgroup')
        print(json.dumps({'uid': os.geteuid(), 'outcome': 'unified-cgroup-unavailable'}))
        return
    group = (MOUNT / location.lstrip('/')).resolve(strict=True)
    if not group.is_relative_to(MOUNT):
        raise RuntimeError('cgroup path outside the unified mount')
    if len(sys.argv) > 1:
        mode = sys.argv[1]
        if mode == 'start':
            run_delegated(group, persistent=True)
        elif mode == 'stop':
            unit = job_unit()
            if (group.parent / unit).exists():
                subprocess.run(['/usr/bin/sudo', '-n', '/usr/bin/systemctl', 'stop', unit], check=True)
        elif mode == 'test-attachment':
            command = [sys.executable, '-B', str(Path(__file__).resolve()), 'verify-attachment']
            run_observer(group, command)
        elif mode == 'verify-attachment':
            flag, parent = sys.argv[2:]
            if flag != '--cgroup-parent' or group != Path(parent) / 'observer':
                raise ValueError('qualification observer outside the prepared unit')
            workload = check_leaf(Path(parent), group)
            if workload.get('outcome') != 'measured' or not workload.get('zero_swap'):
                raise RuntimeError(f'attachment request failed qualification: {workload}')
            print(json.dumps({'attachment': str(group), 'uid': os.getuid(), 'workload': workload}), flush=True)
        elif mode in ('measure', 'measure-native'):
            driver = Path(sys.argv[2]).resolve(strict=True)
            command = [str(driver), *sys.argv[3:]]
            if mode == 'measure':
                command = [sys.executable, '-B', *command]
            if os.environ.get('SMOKE') == 'true':
                if os.environ['SCOPE'] != '218' or os.environ['REPEAT'] != '0':
                    raise ValueError('unexpected historical snapshot or round for smoke')
                if mode == 'measure-native':
                    command.append('--local-only')
                else:
                    area = Path(sys.argv[sys.argv.index('--area') + 1])
                    command = [sys.executable, '-B', str(Path(__file__).resolve()), 'smoke', str(driver), str(area), sys.argv[sys.argv.index('--evidence') + 1]]
            run_observer(group, command)
        elif mode == 'smoke':
            driver, area, evidence, flag, parent = sys.argv[2:]
            if flag != '--cgroup-parent' or group != Path(parent) / 'observer':
                raise ValueError('smoke observer outside the prepared unit')
            smoke_trial(Path(driver), Path(area), Path(parent), Path(evidence))
        elif mode in ('inside', 'hold'):
            original, uid, gid, affinity, unit = sys.argv[2:]
            parent, observer = service_domain(Path(original), int(uid), int(gid), affinity, unit)
            if mode == 'hold':
                os.execl('/usr/bin/sleep', 'sleep', '6h')
            print(json.dumps(delegated_selftest(Path(original), parent, observer), sort_keys=True), flush=True)
        else:
            raise ValueError('unknown benchmark service command')
        return
    if os.environ.get('PROBE_SUITE') == 'delegated-resource-probe':
        run_delegated(group)
        return
    systemd = shutil.which('systemctl')
    version = subprocess.check_output([systemd, '--version'], text=True).splitlines()[0] if systemd else None
    row = {'uid': os.geteuid(), 'gid': os.getegid(), 'kernel': platform.release(), 'arch': platform.machine(),
           'pid1': Path('/proc/1/comm').read_text().strip(), 'systemd': version,
           'image_version': os.environ.get('ImageVersion'), 'original': location,
           'unit': next((p.name for p in (group, *group.parents)
                         if p.name.endswith(('.scope', '.service'))), None),
           'mount_readonly': bool(os.statvfs(MOUNT).f_flag & os.ST_RDONLY), 'ancestry': []}
    for path in (group, *group.parents):
        if not path.is_relative_to(MOUNT):
            break
        row['ancestry'].append({'path': str(path.relative_to(MOUNT)),
            'subtree_control': (path / 'cgroup.subtree_control').read_text().split(),
            'controllers': (path / 'cgroup.controllers').read_text().split(),
            'mkdir_access': os.access(path, os.W_OK | os.X_OK),
            'procs_write_access': os.access(path / 'cgroup.procs', os.W_OK),
            'subtree_write_access': os.access(path / 'cgroup.subtree_control', os.W_OK),
            'limits': {key: (path / key).read_text().strip() for key in LIMITS if (path / key).exists()}})
    row['global_before'] = counters(Path('/proc/vmstat'), ('pswpin', 'pswpout'))
    row['original_sample'] = sample(group)
    here = row['ancestry'][0]
    if row['mount_readonly'] or not here['mkdir_access'] or 'memory' not in here['subtree_control']:
        row['selftest'] = {'outcome': 'no-delegated-memory-child-under-original'}
    else:
        try:
            row['selftest'] = check_leaf(group)
        except PermissionError as error:
            row['selftest'] = {'outcome': 'kernel-denied-delegation', 'error': str(error)}
    row['global_after'] = counters(Path('/proc/vmstat'), ('pswpin', 'pswpout'))
    print(json.dumps(row, sort_keys=True))


if __name__ == '__main__':
    main()
