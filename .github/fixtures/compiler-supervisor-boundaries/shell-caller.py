#!/usr/bin/env python3
"""Qualify live deadline expiry and TERM at the two pinned shell callers."""
import argparse
from contextlib import suppress
import hashlib
import io
import json
import os
from pathlib import Path
import platform
import re
import runpy
import select
import selectors
import shlex
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib

HERE = Path(__file__).resolve().parent
DRIVER = Path(__file__).resolve()
SUPERVISOR = 'trureturing-report-supervisor'
PROFILE = 'Meta/compiler-supervisor'
TOOL = f'http:{SUPERVISOR}'
MEASURE = '.github/actions/lean-compile-layer/measure.sh'
RELEASE_RUN = 'tools/scripts/worktree/lean-cache-run.sh'
COMPAT_RUN = 'tools/scripts/report/report-supervisor.sh'
DIAGNOSTICS = 'tools/scripts/report/runner-diagnostics.py'
PREPARE = 'tools/lean-inspector/build_inputs.py'
PROJECT = 'tools/StrataLint.Lean/StrataLint.Lean.csproj'
ACTIONS = {
    'producer': ('.github/actions/lean-cache-produce/action.yml', 'build', 'lean-cache-slice'),
    'release': ('.github/actions/lean-cache-release-seed/action.yml', 'cold_build', 'lean-release-build'),
}
HOST_FILES = [*(a[0] for a in ACTIONS.values()), MEASURE, 'Makefile',
              'Reg/lakefile.toml', 'Meta/tools-release.json']
MAKE_SETUP_FLAGS = ['-o', 'install-tools', '-o', 'install-reg-interface']
LOG_LIMIT = 128 * 1024


class QualificationError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise QualificationError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, data):
    temporary = path.with_suffix('.tmp')
    with open(temporary, 'w', opener=lambda name, flags: os.open(name, flags, 0o600)) as stream:
        stream.write(json.dumps(data, indent=2) + '\n')
    temporary.replace(path)


def git(repo, *args):
    try:
        return subprocess.check_output(['git', '--no-replace-objects', '-C', str(repo), *args],
                                       timeout=30, stderr=subprocess.DEVNULL, env=git_environment())
    except subprocess.CalledProcessError as error:
        raise QualificationError(f"Git {args[0]} failed in {Path(repo).name} (exit {error.returncode}), source {args[1:]}") from None


def git_environment():
    return dict(PATH=os.environ['PATH'], LC_ALL='C', GIT_CONFIG_GLOBAL=os.devnull,
                GIT_CONFIG_SYSTEM=os.devnull, GIT_TERMINAL_PROMPT='0', GIT_NO_LAZY_FETCH='1')


def parents(repo, revision):
    row = git(repo, 'show', '-s', '--format=%H %P', revision).decode().split()
    require(row[0] == revision, 'input must identify a full commit object ID')
    return row[1:]


def archive_to(repo, revision, path, destination):
    data = git(repo, 'archive', '--format=tar', revision, '--', path)
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(destination, filter='data')


def verify_lineage(args, cfg):
    repo = args.host_repo
    require(parents(repo, cfg['head']) == [cfg['base']], 'candidate parent differs')
    require(parents(repo, cfg['rollback']) == [cfg['head']], 'rollback parent differs')
    require(git(repo, 'diff', '--name-only', cfg['base'], cfg['head']).decode().splitlines()
            == [cfg['profile']], 'corrected declaration delta differs')
    changed = git(repo, 'diff', '--name-only', cfg['head'], cfg['rollback']).decode().splitlines()
    require(changed == [cfg['profile']], 'rollback delta differs from the supervisor pin')
    landing_parents = parents(repo, args.landing)
    require(len(landing_parents) == 2 and landing_parents[1] == cfg['head'],
            'landing did not merge the supplied candidate')
    git(repo, 'merge-base', '--is-ancestor', cfg['base'], landing_parents[0])
    for name in HOST_FILES + [cfg['profile']]:
        require(git(repo, 'show', f'{cfg["head"]}:{name}') ==
                git(repo, 'show', f'{args.landing}:{name}'), f'landing changed {name}')
    lineage = dict(landing_parents=landing_parents, rollback_paths=changed)
    if any(variant != 'base' for variant in args.variant):
        require(args.upstream_repo and args.assets, 'released variants require upstream objects and assets')
        upstream_parents = {cfg[key]: parents(args.upstream_repo, cfg[key]) for key in ('source', 'prior')}
        git(args.upstream_repo, 'merge-base', '--is-ancestor', cfg['prior'], cfg['source'])
        lineage['upstream_parents'] = upstream_parents
        if args.upstream_landing:
            upstream_landing_parents = parents(args.upstream_repo, args.upstream_landing)
            require(cfg['source'] in upstream_landing_parents, 'upstream landing parent differs')
            lineage['upstream_landing'] = dict(sha=args.upstream_landing, parents=upstream_landing_parents)
    return lineage


def process(pid):
    """Read one owned process. Linux supplies exact argv, macOS supplies ps display."""
    result = subprocess.run(['ps', '-ww', '-p', str(pid), '-o', 'ppid=', '-o', 'pgid=',
                             '-o', 'stat=', '-o', 'command='],
                            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=5)
    if result.returncode or not result.stdout:
        return None
    ppid, pgid, status, command = result.stdout.strip().split(None, 3)
    start = subprocess.run(['ps', '-p', str(pid), '-o', 'lstart='],
                           stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=5)
    if start.returncode or not start.stdout.strip():
        return None
    row = dict(pid=pid, ppid=int(ppid), pgid=int(pgid), stat=status,
               command=command, start=start.stdout.strip())
    if sys.platform == 'linux':
        with suppress(FileNotFoundError, ProcessLookupError):
            raw = Path(f'/proc/{pid}/cmdline').read_bytes()
            row['argv'] = [os.fsdecode(arg) for arg in raw.removesuffix(b'\0').split(b'\0')]
    return row


def ancestry(stop):
    rows = []
    pid = os.getpid()
    while pid > 1 and pid not in {row['pid'] for row in rows}:
        row = process(pid)
        require(row is not None, 'owned process disappeared during ancestry capture')
        rows.append(row)
        if row['ppid'] == stop:
            return rows
        pid = row['ppid']
    raise QualificationError('observer escaped the fixture process tree')


def marker(stream, leaf):
    return f'caller-flow-{stream}-{leaf}'.encode() + (b'\0\xff\n' if stream == 'stdout' else b'\0\xfe\n')


def signal_receipt(root, name):
    def received(signum, _frame):
        # Record only a fixed schema, then restore signal termination semantics.
        save(root / (name + '-signal.json'), dict(pid=os.getpid(), signal=signum, epoch=time.time()))
        signal.signal(signum, signal.SIG_DFL)
        os.kill(os.getpid(), signum)
    for signum in (signal.SIGTERM, signal.SIGALRM):
        signal.signal(signum, received)


def detached_child(root):
    reader, writer = os.pipe()
    middle = os.fork()
    if middle == 0:
        os.close(reader)
        os.setsid()
        if os.fork():
            os._exit(0)
        # Retain the real supervisor's inherited stderr and stdout descriptors.
        # An alarm bounds lifetime even if the test controller is interrupted.
        signal_receipt(root, 'detached')
        signal.alarm(100)
        os.write(writer, str(os.getpid()).encode() + b'\n')
        os.close(writer)
        signal.pause()
        os._exit(0)
    os.close(writer)
    try:
        require(os.waitpid(middle, 0)[1] == 0, 'orphan intermediate failed')
        require(select.select([reader], [], [], 5)[0], 'detached child did not signal')
        pid = int(os.read(reader, 64))
    finally:
        os.close(reader)
    row = process(pid)
    require(row and row['ppid'] != middle and row['pgid'] == middle
            and not row['stat'].startswith('Z'), 'detached child was not a live orphan')
    return row


def event(root, tool, argv, next_argv=None):
    row = dict(tool=tool, argv=argv, next_argv=next_argv, pid=os.getpid(),
               ppid=os.getppid(), cwd=str(Path.cwd()),
               outer_deadline_present='PREFLIGHT_DEADLINE_AT' in os.environ)
    data = (json.dumps(row) + '\n').encode()
    require(len(data) <= 8192, 'instrumented argv exceeds the receipt bound')
    fd = os.open(root / 'exec.jsonl', os.O_CREAT | os.O_WRONLY | os.O_APPEND, 0o600)
    try:
        require(os.fstat(fd).st_size + len(data) <= 64 * 8192, 'command evidence exceeds bound')
        require(os.write(fd, data) == len(data), 'short argv receipt')
    finally:
        os.close(fd)


def workload(root, config, leaf, argv):
    host = Path(config['host'])
    scratch = Path(os.environ['TMPDIR'])
    require(Path.cwd() == host, 'workload cwd differs from the selected host')
    require(scratch.name == 'scratch' and scratch.is_dir()
            and scratch.parent.parent == Path(config['state']) / 'runs'
            and not scratch.is_symlink(), 'workload TMPDIR is outside the private run')
    outer_mode = stat.S_IMODE(scratch.parent.stat().st_mode)
    scratch_mode = stat.S_IMODE(scratch.stat().st_mode)
    require(outer_mode == 0o700 and scratch_mode & 0o700 == 0o700
            and scratch.stat().st_uid == os.getuid() == scratch.parent.stat().st_uid,
            'TMPDIR is not private and writable for the worker')
    deadline_present = 'PREFLIGHT_DEADLINE_AT' in os.environ
    require(not deadline_present if leaf == 'prepare-cache' else
            os.environ.get('PREFLIGHT_DEADLINE_AT') == config['deadline'],
            'caller deadline was not preserved/removed at the expected boundary')
    require(os.environ.get('FULL_BUILD') == '1', 'FULL_BUILD did not reach the workload')
    with (scratch / f'caller-flow-{leaf}').open('xb') as stream:
        stream.write(b'alive\n')
    require(leaf != 'Reg', 'second release build unexpectedly entered')
    signal_receipt(root, 'worker')
    signal.alarm(100)
    trace = ancestry(config['controller'])
    save(root / 'worker-start.json', dict(trace=trace))
    orphan = detached_child(root)
    save(root / 'detached-start.json', orphan)
    snapshot = dict(leaf=leaf, argv=argv, host=str(host), scratch=str(scratch),
                    scratch_mode=oct(scratch_mode), run_mode=oct(outer_mode),
                    deadline_present=deadline_present, full_build=True,
                    trace=trace, orphan=orphan, ready_epoch=time.time())
    save(root / f'{leaf}.json', snapshot)
    os.write(1, marker('stdout', leaf))
    os.write(2, marker('stderr', leaf))
    with (root / 'ready').open('wb', buffering=0) as ready:
        ready.write((json.dumps({'leaf': leaf}) + '\n').encode())
    # The admitted leaf remains alive until the real supervisor terminates it.
    # SIGALRM is a last-resort bound and is treated as a failed qualification.
    signal.pause()
    raise QualificationError('worker unexpectedly resumed')


def instrument(root, name, argv):
    config = json.loads((root / 'case.json').read_bytes())
    real = config['programs']
    host = config['host']
    if name == 'make':
        require(argv == config['make_args'], 'original Make business argv differs')
        next_argv = [real[name], *MAKE_SETUP_FLAGS, *argv]
    elif name == 'dotnet':
        prefix = ['run', '--project', f'{host}/{PROJECT}', '--configuration', 'Release', '--',
                  'with-cache-reader', '--', 'lake', '--log-level=error']
        targets = {'Trureturing': ['build', 'Trureturing'], 'Reg': ['-d', f'{host}/Reg', 'build', 'Reg']}
        leaf = argv[-1]
        require(leaf in targets and argv == prefix + targets[leaf], 'Release cache-reader argv differs')
        event(root, name, argv)
        return workload(root, config, leaf, argv)
    elif name == 'python3' and argv[:2] == ['-B', PREPARE]:
        require(argv == config['prepare_args'], 'Make prepare-cache recipe argv differs')
        event(root, name, argv)
        return workload(root, config, 'prepare-cache', argv)
    elif name == 'env':
        require(argv in [config['producer_business'][1:], config['release_business'][4:]],
                'unexpected env entry')
        next_argv = [real[name], *argv]
    else:
        # Record only the argument vectors on the admitted business path.
        next_argv = [real[name], *argv]
    if name != 'python3' or argv[:2] in [[DIAGNOSTICS, '--'], ['-I', '-c']]:
        event(root, name, argv, next_argv)
    os.execv(real[name], next_argv)


def bootstrap_supervisor(args, host, cfg, variant, env):
    if variant == 'base':
        return None, {}
    profile = host / cfg['profile']
    raw = profile.read_bytes()
    source = cfg['prior' if variant == 'rollback' else 'source']
    require(raw.splitlines()[0] == f'# Source {source}'.encode(), 'wrong pin source')
    pin = tomllib.loads(raw.decode())['tools'][TOOL]
    machine = {'arm64': 'arm64', 'aarch64': 'arm64', 'x86_64': 'x64'}[platform.machine()]
    entry = pin['platforms'][f'{"macos" if sys.platform == "darwin" else "linux"}-{machine}']
    sha = entry['checksum'].removeprefix('sha256:')
    require(bool(re.fullmatch(r'[0-9a-f]{64}', sha)), 'invalid supervisor archive checksum')
    asset = args.assets / f'{sha}.tar.gz'
    require(asset.stat().st_size <= 32 * 1024 * 1024 and digest(asset.read_bytes()) == sha,
            'supervisor archive differs from the host pin')
    # The HTTP backend discovers an installed version at this path. Seed only
    # this disposable mise directory with the already checksum-verified package.
    install = Path(env['MISE_DATA_DIR']) / 'installs' / f'http-{SUPERVISOR}' / pin['version']
    install.mkdir(parents=True)
    with tarfile.open(asset) as package:
        package.extractall(install, filter='data')
    program = install / SUPERVISOR
    require(program.is_file() and os.access(program, os.X_OK), 'supervisor binary is missing')
    selected = subprocess.check_output(
        [shutil.which('mise'), '-C', PROFILE, 'which', SUPERVISOR, '--tool', TOOL],
        cwd=host, env=env, timeout=15, stderr=subprocess.DEVNULL,
    )
    require(Path(os.fsdecode(selected).strip()).resolve() == program.resolve(),
            'real mise did not select the checksum-verified binary')
    provenance = json.loads((install / 'provenance.json').read_bytes())
    require(provenance['component'] == SUPERVISOR, 'incorrect package component')
    package_revision = provenance['revision']
    require(bool(re.fullmatch(r'[0-9a-f]{40}', package_revision)), 'invalid package support revision')
    # Pin source is the native entry's commit. Package provenance identifies
    # the separate committed tools revision from which its Bash support came.
    package_source = git(args.upstream_repo, 'show',
                         f'{source}:tools/compiled-judge-runtime/package.py')
    require(f'REVISION = "{package_revision}"'.encode() in package_source.splitlines(),
            'Bash support revision differs from packaging source')
    return program, dict(source=source, pin_sha256=digest(raw), archive_sha256=sha,
                         executable_sha256=digest(program.read_bytes()),
                         support_revision=package_revision,
                         support_sha256=digest((install / COMPAT_RUN).read_bytes()))


def materialize(args, cfg, revision, host):
    host.mkdir()
    for path in HOST_FILES + ([] if revision == cfg['base'] else [cfg['profile']]):
        destination = host / path
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(git(args.host_repo, 'show', f'{revision}:{path}'))
    pin = json.loads((host / 'Meta/tools-release.json').read_bytes())
    require(pin == cfg['aggregate'], 'selected host tools pin differs from the candidate contract')
    archive_to(args.tools_repo, pin['source_sha'], 'tools', host)
    require((host / RELEASE_RUN).is_file(), 'original Release launcher missing from pinned tools source')
    # The original Release script locks the common Git directory. Keep that
    # lock and the install guard entirely inside this isolated host.
    git(host, 'init', '-q')
    objects = Path(os.fsdecode(git(args.host_repo, 'rev-parse', '--path-format=absolute', '--git-path', 'objects')).strip())
    (host / '.git/objects/info/alternates').write_text(str(objects) + '\n')
    git(host, 'update-ref', '--no-deref', 'HEAD', revision)
    require(git(host, 'rev-parse', 'HEAD').decode().strip() == revision, 'selected host HEAD differs')
    return pin


def observed_once(rows, tool, args):
    matches = [row for row in rows if row['tool'] == tool and row['argv'] == args]
    require(len(matches) == 1, f'did not observe exactly one {tool} entry for {args[:2]}')
    return matches[0]


def check_chain(root, config, role, variant, program, steps, *, final=True):
    event_file = root / 'exec.jsonl'
    require(event_file.stat().st_size <= 64 * 8192, 'command evidence exceeds bound')
    rows = [json.loads(line) for line in event_file.read_text().splitlines()]
    require(len(rows) <= 64, 'too many command observations')
    business = (['env', '-u', 'PREFLIGHT_DEADLINE_AT', 'make', *config['make_args']]
                if role == 'producer' else
                ['bash', MEASURE, '--compile', 'env', 'FULL_BUILD=1', 'bash', RELEASE_RUN, '--build-release'])
    supervisor_role = ACTIONS[role][2]
    host = config['host']
    if program:
        supervisor = [str(program), '--host-root', host, '--role', supervisor_role, '--', *business]
        observed_once(rows, 'mise', ['-C', PROFILE, 'install', TOOL])
        observed_once(rows, 'mise', ['-C', PROFILE, 'which', SUPERVISOR, '--tool', TOOL])
        support = program.parent / COMPAT_RUN
        bash_args = ([str(support), host, supervisor_role, '', '124', *business] if variant != 'rollback'
                     else [str(support), host, '--role', supervisor_role, '--', *business])
    else:
        supervisor = ['bash', COMPAT_RUN, '--role', supervisor_role, '--', *business]
        bash_args = supervisor[1:]
    owner = observed_once(rows, 'bash', bash_args)
    require(owner['cwd'] == host and owner['outer_deadline_present'],
            'supervisor did not receive the host cwd and outer deadline')
    if role == 'producer':
        diag = observed_once(rows, 'python3', [DIAGNOSTICS, '--', *supervisor])
        require(diag['pid'] == owner['pid'], 'diagnostics did not exec into the supervisor owner')
        env = observed_once(rows, 'env', business[1:])
        make = observed_once(rows, 'make', config['make_args'])
        require(env['pid'] == make['pid'] and make['ppid'] == owner['pid']
                and env['outer_deadline_present'] and not make['outer_deadline_present'],
                'env did not exec into real Make under the supervisor')
        recipe = observed_once(rows, 'python3', config['prepare_args'])
        require(recipe['pid'] == steps[0]['trace'][0]['pid']
                and make['pid'] in {row['pid'] for row in steps[0]['trace']},
                'Make recipe ancestry differs')
    else:
        measure = observed_once(rows, 'bash', business[1:])
        env = observed_once(rows, 'env', business[4:])
        launch = observed_once(rows, 'bash', [RELEASE_RUN, '--build-release'])
        require(measure['ppid'] == owner['pid'] and env['ppid'] == measure['pid']
                and env['pid'] == launch['pid'], 'Release entry ancestry differs')
        guards = [row for row in rows if row['tool'] == 'python3' and row['argv'][:2] == ['-I', '-c']
                  and row['argv'][-1] == '--build-release']
        require(len(guards) <= 1, 'unexpected Release installation guard count')
        if guards:
            require(guards[0]['pid'] == launch['pid'], 'Release launcher did not exec into its guard')
        for step in steps:
            leaf = observed_once(rows, 'dotnet', step['argv'])
            trace = {row['pid'] for row in step['trace']}
            require(leaf['pid'] == step['trace'][0]['pid']
                    and {owner['pid'], measure['pid'], launch['pid']} <= trace,
                    'Release cache-reader ancestry differs')
    disk = [row for row in rows if row['tool'] == 'df']
    require((disk or not final) and all(row['argv'] == ['-Pk', host] for row in disk),
            'resource scanner disk scope differs')
    require(owner['pid'] in {row['pid'] for row in steps[0]['trace']},
            'supervisor identity absent from live worker ancestry')
    argv_evidence = 'diagnostics entry' if role == 'producer' else 'observed Bash entry'
    if program and role == 'release':
        argv_evidence = 'committed caller and verified mise selection, with same-PID Bash dispatch'
    return dict(supervisor_argv=supervisor, supervisor_argv_evidence=argv_evidence,
                supervisor_bash_pid=owner['pid'],
                events=rows, disk=[row['argv'] for row in disk])



def same_live(row):
    current = process(row['pid'])
    return (current is not None and not current['stat'].startswith('Z')
            and current['start'] == row['start'] and current['pgid'] == row['pgid'])


def snapshot(root, leaf):
    path = root / f'{leaf}.json'
    return json.loads(path.read_bytes()) if path.is_file() else None


def owned_rows(first):
    if first is None:
        return []
    return [first['orphan'], *first['trace']]


def stop_owned(root, proc, first):
    # Captured process groups include the supervised build and detached child.
    # Match the recorded live identities before signalling any residual member.
    rows = owned_rows(first)
    if first is None:
        early_worker = root / 'worker-start.json'
        early_orphan = root / 'detached-start.json'
        if early_worker.exists():
            rows.extend(json.loads(early_worker.read_bytes())['trace'])
        if early_orphan.exists():
            rows.append(json.loads(early_orphan.read_bytes()))
    groups = {row['pgid'] for row in rows if same_live(row)}
    for group in groups:
        require(group != os.getpgrp(), 'cleanup group overlaps controller')
        with suppress(ProcessLookupError):
            os.killpg(group, signal.SIGKILL)
    if proc.returncode is None:
        with suppress(ProcessLookupError):
            os.killpg(proc.pid, signal.SIGKILL)
        proc.wait(timeout=5)


def stream_summary(buffers):
    return {name: dict(bytes=len(data), sha256=digest(data)) for name, data in buffers.items()}


def collect(root, command, env, config, leaf, trigger, ready_fifo, read_ready,
            owner_at_ready, *, needs_measure):
    """One event-driven wait for the ready FIFO and separate child pipes."""
    buffers = {'stdout': bytearray(), 'stderr': bytearray()}
    first = None
    trigger_receipt = None
    report = dict(trigger=trigger, caller_exit=None, trigger_receipt=None)
    hard_limit = time.monotonic() + 85
    ready_limit = time.monotonic() + 40
    with ready_fifo(root / 'ready') as reader:
        proc = subprocess.Popen(command, cwd=config['host'], env=env,
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, start_new_session=True, bufsize=0)
        try:
            with selectors.DefaultSelector() as events:
                events.register(reader, selectors.EVENT_READ, 'ready')
                events.register(proc.stdout, selectors.EVENT_READ, 'stdout')
                events.register(proc.stderr, selectors.EVENT_READ, 'stderr')
                while events.get_map():
                    end = hard_limit if trigger_receipt else min(ready_limit, hard_limit)
                    remaining = end - time.monotonic()
                    require(remaining > 0, 'event collection deadline expired')
                    batch = events.select(remaining)
                    require(bool(batch), 'event collection deadline expired')
                    for key, _ in batch:
                        if key.data == 'ready':
                            require(read_ready(reader, 0) == {'leaf': leaf},
                                    'unexpected workload readiness')
                            events.unregister(reader)
                            first = snapshot(root, leaf)
                            require(first is not None, 'missing live worker snapshot')
                            report['child'] = first
                        else:
                            data = os.read(key.fd, 16384)
                            if not data:
                                events.unregister(key.fileobj)
                                continue
                            buf = buffers[key.data]
                            require(len(buf) + len(data) <= LOG_LIMIT, 'bounded stream capture exceeded')
                            buf.extend(data)
                    if first and trigger_receipt is None:
                        measured = b'LEAN_RUNNER_RESOURCES ' in buffers['stdout']
                        markers = all(marker(name, leaf) in buf for name, buf in buffers.items())
                        if markers and (measured or not needs_measure):
                            require(same_live(first['trace'][0]) and same_live(first['orphan']),
                                    'worker or detached child ceased before the trigger')
                            scratch = Path(first['scratch'])
                            require(scratch.is_dir() and
                                    (scratch / f'caller-flow-{leaf}').read_bytes() == b'alive\n',
                                    'private scratch absent at readiness')
                            owner = owner_at_ready(first)
                            require(same_live(owner), 'attributable supervisor ceased before trigger')
                            now = time.time()
                            require(now < int(config['deadline']) - 2,
                                    'insufficient live deadline margin at trigger')
                            trigger_receipt = dict(epoch=now, worker_alive=True, detached_alive=True,
                                                   supervisor=owner, deadline=int(config['deadline']),
                                                   private_scratch_alive=True, measure_live=measured,
                                                   externally_delivered_signal=None)
                            if trigger == 'term':
                                os.kill(owner['pid'], signal.SIGTERM)
                                trigger_receipt['externally_delivered_signal'] = 'SIGTERM'
                            report['trigger_receipt'] = trigger_receipt
            report['caller_exit'] = proc.wait(timeout=5)
            require(trigger_receipt is not None, 'caller exited before live trigger')
            report['return_epoch'] = time.time()
            report['after_return'] = {
                str(row['pid']): same_live(row) for row in owned_rows(first)
            }
            report['scratch_exists_after_return'] = Path(first['scratch']).parent.exists()
            report['streams'] = stream_summary(buffers)
            return report, buffers
        except BaseException as error:
            # Retain bounded, structured observations even on a failed trigger.
            # Exceptions from external commands can include arbitrary output.
            report['failure'] = (str(error) if isinstance(error, QualificationError)
                                 else type(error).__name__)
            report['streams'] = stream_summary(buffers)
            first = first or snapshot(root, leaf)
            if first:
                report['child'] = first
                report['alive_before_fixture_cleanup'] = {
                    str(row['pid']): same_live(row) for row in owned_rows(first)
                }
            # A caller exit may already be observable even if readiness failed.
            try:
                report['caller_exit'] = proc.wait(timeout=0)
            except subprocess.TimeoutExpired:
                pass
            save(root / 'partial.json', report)
            raise
        finally:
            first = first or snapshot(root, leaf)
            stop_owned(root, proc, first)
            proc.stdout.close()
            proc.stderr.close()


def cancel_evidence(root, report, buffers, config, role, leaf):
    """Extract only fixed, role-attributable records from the two streams."""
    trigger = report['trigger']
    first = report['child']
    out, err = buffers['stdout'], buffers['stderr']
    marker_receipts = {}
    for stream, data, other in [('stdout', out, err), ('stderr', err, out)]:
        wanted = marker(stream, leaf)
        require(data.count(wanted) == 1 and wanted not in other, 'binary stream marker mismatch')
        marker_receipts[stream] = wanted.hex()
    report['streams']['markers'] = marker_receipts
    pattern = (rb'RESOURCE_OBSERVATION stage=' + f'report-supervisor-{ACTIONS[role][2]}'.encode()
               + rb' disk_free_kb=[0-9]+ fd_soft_limit=(?:[0-9]+|unknown)'
                 rb' fd_peak=(?:[0-9]+|unknown) rss_peak_kb=(?:[0-9]+|unknown)')
    resource = re.findall(pattern, err)
    require(len(resource) == 1 and b'RESOURCE_OBSERVATION stage=' not in out,
            'missing separate role-specific resource receipt')
    report['resource'] = resource[0].decode()
    deadline_notice = b'PREFLIGHT_BUDGET_EXHAUSTED owner=outer-deadline'
    occurrences = err.count(deadline_notice)
    report['deadline_notice_count'] = occurrences
    require(occurrences == (1 if trigger == 'deadline' else 0), 'unexpected timeout diagnostic')
    measures = []
    for line in out.splitlines():
        if line.startswith(b'LEAN_RUNNER_RESOURCES '):
            reading = json.loads(line.removeprefix(b'LEAN_RUNNER_RESOURCES '))
            fields = {key: reading[key] for key in ('disk_available_bytes', 'disk_total_bytes', 'cpus')}
            require(all(type(value) is int and value >= 0 for value in fields.values()),
                    'unexpected measure field type')
            measures.append(fields)
    report['measure'] = measures
    if trigger == 'deadline':
        require(report['return_epoch'] >= int(config['deadline']), 'caller returned before deadline expiry')
    signals = {}
    for name, identity in [('worker', first['trace'][0]), ('detached', first['orphan'])]:
        file = root / f'{name}-signal.json'
        receipt = json.loads(file.read_bytes()) if file.is_file() else None
        if receipt:
            require(receipt['pid'] == identity['pid'] and receipt['signal'] == signal.SIGTERM,
                    'unexpected worker termination receipt')
            require(receipt['epoch'] >= report['trigger_receipt']['epoch'],
                    'worker terminated before the trigger')
            if trigger == 'deadline':
                require(receipt['epoch'] >= int(config['deadline']),
                        'worker received termination before expiry')
        signals[name] = receipt
    report['child_outcome'] = dict(
        worker_signal_receipt=signals['worker'], detached_signal_receipt=signals['detached'],
        voluntary_exit=None, direct_wait_status=None,
        wait_status_evidence='launcher owns child wait; worker records TERM before default signal termination',
    )
    require(signals['worker'] is not None, 'worker did not record supervisor TERM')
    require(not any(report['after_return'].values()), 'owned process survived caller return')
    require(not report['scratch_exists_after_return'], 'private run survived caller return')


def case(args, cfg, revision, variant, role, trigger, root):
    import yaml

    action, step_id, supervisor_role = ACTIONS[role]
    host = root / 'host'
    pin = materialize(args, cfg, revision, host)
    path = host / action
    action_document = yaml.safe_load(path.read_bytes())
    [step] = [item for item in action_document['runs']['steps'] if item.get('id') == step_id]
    run = step['run']
    require(step['shell'] == 'bash' and '${{' not in run, 'unexpected composite run form')
    programs = {name: shutil.which(name) for name in ('bash', 'df', 'env', 'make', 'mise')}
    programs['python3'] = sys.executable
    required = ['bash', 'df', 'env', 'make', 'python3'] + ([] if variant == 'base' else ['mise'])
    require(all(programs[name] for name in required), 'required host program missing')
    for folder in ['bin', 'state', 'runner-temp', 'user-config', 'mise-cache', 'mise-state']:
        (root / folder).mkdir(mode=0o700)
    env = {
        'PATH': str(root / 'bin') + os.pathsep + os.environ['PATH'],
        'LC_ALL': 'C', 'PYTHONDONTWRITEBYTECODE': '1',
        'GITHUB_WORKSPACE': str(host), 'GITHUB_OUTPUT': str(root / 'step-output'),
        'RUNNER_TEMP': str(root / 'runner-temp'), 'TMPDIR': str(root / 'runner-temp'),
        'MISE_DATA_DIR': str(root / 'mise-data'), 'MISE_CACHE_DIR': str(root / 'mise-cache'),
        'MISE_STATE_DIR': str(root / 'mise-state'), 'MISE_CONFIG_DIR': str(root / 'user-config'),
        'MISE_GLOBAL_CONFIG_FILE': str(root / 'user-config/mise.toml'),
        'MISE_TRUSTED_CONFIG_PATHS': str(host), 'MISE_CEILING_PATHS': str(host),
        'STRATALINT_SUPERVISOR_ROOT': str(root / 'state'),
        'TRURETURING_INTERFACE_INVENTORY': '', 'TRURETURING_REG_MANIFEST': '',
        'GIT_CONFIG_GLOBAL': os.devnull, 'GIT_CONFIG_SYSTEM': os.devnull,
        'GIT_TERMINAL_PROMPT': '0', 'GIT_NO_LAZY_FETCH': '1',
    }
    # These are the resolved literal inputs of the two production steps.
    env.update({key: str(value) for key, value in step.get('env', {}).items()
                if isinstance(value, (str, int)) and '${{' not in str(value)})
    program, provenance = bootstrap_supervisor(args, host, cfg, variant, env)
    for tool in required + ['dotnet']:
        shim = root / 'bin' / tool
        command = [sys.executable, '-B', str(DRIVER), 'shim', str(root), tool]
        shim.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n')
        shim.chmod(0o700)
    deadline = str(int(time.time()) + (args.deadline_seconds if trigger == 'deadline' else 180))
    env['STRATALINT_BUILD_TIMEOUT_SECONDS'] = '120'
    if role == 'producer':
        env.update(STRATALINT_CACHE_PRODUCER_DEADLINE_AT=deadline, REGENERATE_REPORTS='true',
                   STRATALINT_NATIVE_BATCH_MODULES='1', PARTIAL_INDEXED_PROJECT='false')
    else:
        env['PREFLIGHT_DEADLINE_AT'] = deadline
    make_args = ['lean-cache-prepare', 'FULL_BUILD=1', 'REGENERATE_REPORT_ARTIFACTS=1']
    config = dict(host=str(host), state=str(root / 'state'), programs=programs,
                  deadline=deadline, controller=os.getpid(), make_args=make_args,
                  prepare_args=['-B', PREPARE, 'prepare-cache', '--regenerate'],
                  producer_business=['env', '-u', 'PREFLIGHT_DEADLINE_AT', 'make', *make_args],
                  release_business=['bash', MEASURE, '--compile', 'env', 'FULL_BUILD=1',
                                    'bash', RELEASE_RUN, '--build-release'])
    save(root / 'case.json', config)
    output = root / 'step-output'
    output.touch(mode=0o600)
    command = [programs['bash'], '-e', '-o', 'pipefail', '-c', run]
    files = [action, MEASURE, 'Makefile', RELEASE_RUN, COMPAT_RUN, PREPARE, DIAGNOSTICS,
             'tools/lean-inspector/native.py', 'tools/scripts/workflow/judge-lean-producer.sh',
             'tools/scripts/worktree/lean-git/git']
    source = dict(action=action, step=step_id, document_sha256=digest(path.read_bytes()),
                  shell_argv=command, tools_source=pin['source_sha'],
                  files_sha256={name: digest((host / name).read_bytes()) for name in files},
                  supervisor=provenance)
    leaf = 'prepare-cache' if role == 'producer' else 'Trureturing'
    ready_fifo, read_ready = (args.helpers[name] for name in ('ready_fifo', 'read_ready'))

    def owner_at_ready(first):
        chain = check_chain(root, config, role, variant, program, [first], final=False)
        [owner] = [row for row in first['trace'] if row['pid'] == chain['supervisor_bash_pid']]
        require(COMPAT_RUN in owner['command'], 'live owner is outside the committed supervisor launcher')
        return owner

    identity = dict(host_revision=revision, target=cfg['lane'], variant=variant, role=role,
                    source=source, cwd=str(host), trigger=trigger, deadline=deadline)
    report = identity.copy()
    unrelated = subprocess.Popen(['/bin/sh', '-c', 'printf ready; read line; printf "%s" "$line"'],
                                 stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                 stderr=subprocess.DEVNULL, start_new_session=True)
    try:
        require(select.select([unrelated.stdout], [], [], 5)[0] and
                unrelated.stdout.read(5) == b'ready', 'unrelated process failed to start')
        observed, buffers = collect(root, command, env, config, leaf, trigger, ready_fifo, read_ready,
                                    owner_at_ready, needs_measure=(role == 'release'))
        report.update(observed)
        # Preserve the actual caller result and admit only the two known output formats.
        with output.open('rb') as stream:
            stored = stream.read(1025)
        require(len(stored) <= 1024, 'step output exceeds bound')
        lines = stored.splitlines()
        admitted = [line.decode() for line in lines
                    if re.fullmatch(rb'(?:exit_code=[0-9]{1,3}|checkpoint=(?:true|false))', line)]
        report['observed_business'] = dict(shell_exit=report['caller_exit'], action_outputs=admitted,
                                           unexpected_lines=len(lines) - len(admitted),
                                           output_bytes=len(stored), output_sha256=digest(stored))
        if role == 'release' and admitted == ['checkpoint=true'] and report['caller_exit'] == 0:
            report['raw_supervisor_exit'] = 124
            report['raw_supervisor_exit_evidence'] = 'source branch uniquely maps 124 to checkpoint=true'
        else:
            report['raw_supervisor_exit'] = report['caller_exit']
            report['raw_supervisor_exit_evidence'] = 'caller exit status'
        cancel_evidence(root, report, buffers, config, role, leaf)
        report['chain'] = check_chain(root, config, role, variant, program, [report['child']])
        require(bool(report['measure']) == (role == 'release'), 'measure scope differs')
        require(not (root / 'Reg.json').exists(), 'second release build entered after cancellation')
        raw = 124 if trigger == 'deadline' else 143
        business_exit = 0 if raw == 124 and role == 'release' else raw
        expected_outputs = ([f'exit_code={raw}'] if role == 'producer' else
                            ['checkpoint=true'] if raw == 124 else [])
        require(report['caller_exit'] == business_exit and report['raw_supervisor_exit'] == raw
                and lines == [line.encode() for line in expected_outputs],
                'caller exit or mapped business output differs')
        report.update(
            timeout=(trigger == 'deadline'), signal=('SIGTERM' if trigger == 'term' else None),
            mapped_business=dict(shell_exit=business_exit, action_outputs=expected_outputs),
        )
        require(unrelated.communicate(b'survived\n', timeout=5)[0] == b'survived',
                'unrelated process did not survive caller')
        report['unrelated_survived'] = True
        require(all(digest((host / name).read_bytes()) == sha
                    for name, sha in source['files_sha256'].items()), 'production source bytes changed')
        if program:
            require(digest(program.read_bytes()) == provenance['executable_sha256'] and
                    digest((program.parent / COMPAT_RUN).read_bytes()) == provenance['support_sha256'],
                    'package launcher bytes changed')
        report['source_unchanged'] = True
        report['qualified'] = True
        return report
    except BaseException as error:
        partial = root / 'partial.json'
        if partial.exists():
            report.update(json.loads(partial.read_bytes()))
        report['qualified'] = False
        report['failure'] = (str(error) if isinstance(error, QualificationError)
                             else type(error).__name__)
        return report
    finally:
        if unrelated.returncode is None:
            with suppress(ProcessLookupError):
                unrelated.kill()
            unrelated.wait(timeout=5)


def comparison(row):
    return {
        'raw_supervisor_exit': row['raw_supervisor_exit'],
        'caller_exit': row['caller_exit'],
        'mapped_business': row['mapped_business'],
        'timeout': row['timeout'], 'signal': row['signal'],
        'worker_signal': row['child_outcome']['worker_signal_receipt']['signal'],
        'child_cleanup': not any(row['after_return'].values()),
        'private_cleanup': not row['scratch_exists_after_return'],
        'resource_role': row['resource'].split()[1],
        'disk_scans_selected_host': all(argv == ['-Pk', row['cwd']] for argv in row['chain']['disk']),
        'markers': row['streams']['markers'],
        'unrelated_survived': row['unrelated_survived'],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('candidate', 'host-repo', 'tools-repo', 'output', 'temp-root'):
        parser.add_argument(f'--{name}', type=Path, required=True)
    for name in ('assets', 'upstream-repo'):
        parser.add_argument(f'--{name}', type=Path, required=True)
    parser.add_argument('--landing', required=True)
    parser.add_argument('--upstream-landing')
    parser.add_argument('--live-helper', type=Path, default=HERE / 'live-contract.py')
    parser.add_argument('--variant', choices=['base', 'rollback', 'landing'], action='append')
    parser.add_argument('--role', choices=list(ACTIONS), action='append')
    parser.add_argument('--trigger', choices=['deadline', 'term'], action='append')
    parser.add_argument('--deadline-seconds', type=int, default=30)
    args = parser.parse_args()
    args.variant = args.variant or ['base', 'rollback', 'landing']
    args.role = args.role or list(ACTIONS)
    args.trigger = args.trigger or ['deadline', 'term']
    require(10 <= args.deadline_seconds <= 50, 'deadline must be 10..50 seconds')
    require(all(len(values) == len(set(values)) for values in (args.variant, args.role, args.trigger)),
            'case selection repeated')
    args.helpers = runpy.run_path(str(args.live_helper.resolve()))
    require(sys.version_info >= (3, 12) and sys.platform in ['linux', 'darwin'],
            'qualification requires Python 3.12+ on Linux or macOS')
    cfg = json.loads(args.candidate.read_bytes())
    require(cfg.get('landing', args.landing) == args.landing, 'selected landing differs from lane config')
    refs = dict(base=cfg['historical'], rollback=cfg['rollback'], landing=args.landing)
    lineage = verify_lineage(args, cfg)
    parents(args.host_repo, cfg['historical'])
    lineage['historical'] = cfg['historical']
    # A real historical baseline has no standalone profile.
    for revision in refs.values():
        parents(args.host_repo, revision)
    args.temp_root.mkdir(parents=True, exist_ok=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    report = dict(system=platform.system(), arch=platform.machine(), lane=cfg['lane'],
                  refs=refs, lineage=lineage, cases={}, comparisons={})
    for variant in args.variant:
        revision = refs[variant]
        pin = cfg['aggregate'] if variant == 'base' else cfg['aggregate_at_head']
        selected = cfg | dict(base=cfg['historical'], aggregate=pin)
        for role in args.role:
            for trigger in args.trigger:
                key = f'{variant}/{role}/{trigger}'
                with tempfile.TemporaryDirectory(prefix='shell-caller-', dir=args.temp_root.resolve()) as td:
                    try:
                        row = case(args, selected, revision, variant, role, trigger, Path(td))
                    except Exception as error:
                        row = dict(qualified=False, variant=variant, role=role, trigger=trigger,
                                   host_revision=revision, failure=(str(error) if isinstance(error, QualificationError)
                                                                    else type(error).__name__))
                row['case_root_removed'] = not Path(td).exists()
                report['cases'][key] = row
                save(args.output, report)
                print(f'{cfg["lane"]} {key} qualified={row["qualified"]}', flush=True)
    for role in args.role:
        for trigger in args.trigger:
            cases = {variant: report['cases'][f'{variant}/{role}/{trigger}'] for variant in args.variant}
            passed = all(row['qualified'] and row['case_root_removed'] for row in cases.values())
            rows = {variant: comparison(row) for variant, row in cases.items()} if passed else {}
            matched = passed and all(value == next(iter(rows.values())) for value in rows.values())
            report['comparisons'][f'{role}/{trigger}'] = dict(variants=list(cases), qualified=passed,
                                                              matched=matched and len(rows) > 1, outcomes=rows)
    report['qualified'] = all(row['qualified'] and (row['matched'] or len(args.variant) == 1)
                              for row in report['comparisons'].values())
    save(args.output, report)
    return 0 if report['qualified'] else 1


if __name__ == '__main__':
    try:
        if sys.argv[1:2] == ['shim']:
            raise SystemExit(instrument(Path(sys.argv[2]), sys.argv[3], sys.argv[4:]))
        if sys.argv[1:2] == ['smoke-worker']:
            root = Path(sys.argv[2])
            config = json.loads((root / 'case.json').read_bytes())
            raise SystemExit(workload(root, config, 'Trureturing', ['smoke-worker']))
        raise SystemExit(main())
    except Exception as error:
        # No traceback or arbitrary subprocess output may enter hosted evidence.
        print(str(error) if isinstance(error, QualificationError) else type(error).__name__,
              file=sys.stderr)
        raise SystemExit(1)
