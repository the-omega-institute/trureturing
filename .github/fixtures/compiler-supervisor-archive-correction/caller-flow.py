#!/usr/bin/env python3
"""Qualify the admitted cache producer and Release caller from pinned source."""
import argparse
from concurrent.futures import ThreadPoolExecutor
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


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, data):
    temporary = path.with_suffix('.tmp')
    temporary.write_text(json.dumps(data, indent=2) + '\n')
    temporary.replace(path)


def git(repo, *args):
    return subprocess.check_output(['git', '--no-replace-objects', '-C', str(repo), *args],
                                   timeout=30)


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
    row = dict(pid=pid, ppid=int(ppid), pgid=int(pgid), stat=status, command=command)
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
        if pid == stop:
            return rows
        pid = row['ppid']
    raise RuntimeError('observer escaped the fixture process tree')


def marker(stream, leaf):
    return f'caller-flow-{stream}-{leaf}'.encode() + (b'\0\xff\n' if stream == 'stdout' else b'\0\xfe\n')


def detached_child():
    reader, writer = os.pipe()
    middle = os.fork()
    if middle == 0:
        os.close(reader)
        os.setsid()
        if os.fork():
            os._exit(0)
        # Retain the real supervisor's inherited stderr and stdout descriptors.
        # An alarm bounds lifetime even if the test controller is interrupted.
        signal.alarm(90)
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
    first = leaf != 'Reg'
    orphan = detached_child() if first else None
    snapshot = dict(leaf=leaf, argv=argv, host=str(host), scratch=str(scratch),
                    scratch_mode=oct(scratch_mode), run_mode=oct(outer_mode),
                    deadline_present=deadline_present, full_build=True,
                    trace=ancestry(config['controller']), orphan=orphan)
    save(root / f'{leaf}.json', snapshot)
    os.write(1, marker('stdout', leaf))
    os.write(2, marker('stderr', leaf))
    if first:
        with (root / 'ready').open('wb', buffering=0) as ready:
            ready.write((json.dumps({'leaf': leaf}) + '\n').encode())
        with (root / 'proceed').open('rb', buffering=0) as gate:
            require(select.select([gate], [], [], 30)[0] and gate.read(1) == b'1',
                    'controller did not release the workload')
    return config['exit'] if first else 0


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


def read_stream(stream, notice=None):
    data = bytearray()
    total = 0
    with stream:
        while chunk := stream.read1(16384):
            total += len(chunk)
            data.extend(chunk[:max(0, LOG_LIMIT - len(data))])
            if notice and b'LEAN_RUNNER_RESOURCES ' in data:
                notice.set()
    return bytes(data), total


def observed_once(rows, tool, args):
    matches = [row for row in rows if row['tool'] == tool and row['argv'] == args]
    require(len(matches) == 1, f'did not observe exactly one {tool} entry for {args[:2]}')
    return matches[0]


def check_chain(root, config, role, variant, program, steps):
    rows = [json.loads(line) for line in (root / 'exec.jsonl').read_text().splitlines()]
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
    require(disk and all(row['argv'] == ['-Pk', host] for row in disk), 'resource scanner disk scope differs')
    argv_evidence = 'diagnostics entry' if role == 'producer' else 'observed Bash entry'
    if program and role == 'release':
        argv_evidence = 'committed caller and verified mise selection, with same-PID Bash dispatch'
    return dict(supervisor_argv=supervisor, supervisor_argv_evidence=argv_evidence,
                supervisor_bash_pid=owner['pid'],
                events=rows, disk=[row['argv'] for row in disk])


def case(args, cfg, revision, variant, role, exit_code, temporary):
    import threading
    import yaml

    action, step_id, supervisor_role = ACTIONS[role]
    root = temporary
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
    }
    # Consume the composite's literal env inputs. Expression inputs are
    # supplied as their resolved action values, with credentials omitted.
    env.update({key: str(value) for key, value in step.get('env', {}).items()
                if isinstance(value, (str, int)) and '${{' not in str(value)})
    deadline = str(int(time.time()) + 600)
    if role == 'producer':
        env.update(STRATALINT_CACHE_PRODUCER_DEADLINE_AT=deadline, REGENERATE_REPORTS='true',
                   STRATALINT_NATIVE_BATCH_MODULES='1', PARTIAL_INDEXED_PROJECT='false')
    else:
        env.update(PREFLIGHT_DEADLINE_AT=deadline, STRATALINT_BUILD_TIMEOUT_SECONDS='120')
    program, provenance = bootstrap_supervisor(args, host, cfg, variant, env)
    for tool in required + ['dotnet']:
        shim = root / 'bin' / tool
        command = [sys.executable, '-B', str(DRIVER), 'shim', str(root), tool]
        shim.write_text('#!/bin/sh\nexec ' + shlex.join(command) + ' "$@"\n')
        shim.chmod(0o700)
    config = dict(host=str(host), state=str(root / 'state'), programs=programs, exit=exit_code,
                  deadline=deadline, controller=os.getpid(),
                  make_args=['lean-cache-prepare', 'FULL_BUILD=1', 'REGENERATE_REPORT_ARTIFACTS=1'],
                  prepare_args=['-B', PREPARE, 'prepare-cache', '--regenerate'])
    save(root / 'case.json', config)
    output = root / 'step-output'
    output.touch(mode=0o600)
    command = [programs['bash'], '-e', '-o', 'pipefail', '-c', run]
    ready_fifo, read_ready, ran = (args.helpers[name] for name in ('ready_fifo', 'read_ready', 'ran'))
    with ready_fifo(root / 'ready') as reader, ready_fifo(root / 'proceed') as gate:
        unrelated = subprocess.Popen(['/bin/sh', '-c', 'printf ready; read line; printf "%s" "$line"'],
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, start_new_session=True)
        require(unrelated.stdout.read(5) == b'ready', 'unrelated process failed to start')
        proc = subprocess.Popen(command, cwd=host, env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        released = False
        leaf = 'prepare-cache' if role == 'producer' else 'Trureturing'
        paths = [root / f'{leaf}.json']
        measure_notice = threading.Event()
        with ThreadPoolExecutor(max_workers=3) as pool:
            stdout = pool.submit(read_stream, proc.stdout, measure_notice)
            stderr = pool.submit(read_stream, proc.stderr)
            finished = pool.submit(proc.wait)
            try:
                require(read_ready(reader, 35) == {'leaf': leaf}, 'unexpected readiness event')
                first = json.loads(paths[0].read_bytes())
                require(ran(first['orphan']['pid']) and Path(first['scratch']).is_dir()
                        and (Path(first['scratch']) / f'caller-flow-{leaf}').read_bytes() == b'alive\n',
                        'the detached child or its TMPDIR was not live at readiness')
                if role == 'release':
                    require(measure_notice.wait(10), 'real measure sampler emitted no live receipt')
                os.write(gate, b'1')
                released = True
                status = finished.result(timeout=35)
                orphan_alive = ran(first['orphan']['pid'])
                require(unrelated.poll() is None and unrelated.communicate(b'survived\n')[0] == b'survived',
                        'the unrelated process did not survive the caller')
                out, out_count = stdout.result(timeout=10)
                err, err_count = stderr.result(timeout=10)
            except Exception as error:
                if not released:
                    os.write(gate, b'1')
                if proc.returncode is None:
                    with suppress(ProcessLookupError):
                        os.killpg(proc.pid, signal.SIGTERM)
                if paths[0].is_file():
                    original = json.loads(paths[0].read_bytes())['orphan']
                    current = process(original['pid'])
                    if current and current['pgid'] == original['pgid'] and current['command'] == original['command']:
                        with suppress(ProcessLookupError):
                            os.kill(original['pid'], signal.SIGKILL)
                if unrelated.poll() is None:
                    unrelated.kill()
                unrelated.wait()
                # Digest the failed streams without copying diagnostics or environment.
                diagnostic = {}
                for label, future in [('stdout', stdout), ('stderr', stderr)]:
                    if future.done():
                        data, count = future.result()
                        diagnostic[label] = dict(bytes=count, sha256=digest(data))
                raise RuntimeError(f'{variant}/{role}/{exit_code}: {error}, streams={diagnostic}') from error

    require(max(out_count, err_count) <= LOG_LIMIT, 'caller output exceeded the bounded capture')
    expected_status = 2 if role == 'producer' and exit_code else exit_code
    expected_outputs = [f'exit_code={expected_status}'] if role == 'producer' else []
    require(status == expected_status and output.read_text().splitlines() == expected_outputs,
            f'caller status or outputs differ for {variant}/{role}/{exit_code}: {status}')
    require(not orphan_alive, 'supervisor returned with a detached child still alive')
    if role == 'release' and exit_code == 0:
        paths.append(root / 'Reg.json')
    steps = [json.loads(path.read_bytes()) for path in paths]
    scratch = Path(steps[0]['scratch'])
    require(not scratch.parent.exists() and all(row['scratch'] == str(scratch) for row in steps),
            'per-run private scratch was not removed after return')
    markers = {}
    for row in steps:
        name = row['leaf']
        for stream, data, opposite in [('stdout', out, err), ('stderr', err, out)]:
            wanted = marker(stream, name)
            require(data.count(wanted) == 1 and wanted not in opposite, 'binary stream marker mismatch')
            markers[f'{name}:{stream}'] = wanted.hex()
    pattern = (rb'RESOURCE_OBSERVATION stage=' + f'report-supervisor-{supervisor_role}'.encode()
               + rb' disk_free_kb=[0-9]+ fd_soft_limit=(?:[0-9]+|unknown)'
                 rb' fd_peak=(?:[0-9]+|unknown) rss_peak_kb=(?:[0-9]+|unknown)')
    resource = re.findall(pattern, err)
    require(len(resource) == 1 and b'RESOURCE_OBSERVATION stage=' not in out,
            'missing separate role-specific resource receipt')
    readings = []
    for line in out.splitlines():
        if line.startswith(b'LEAN_RUNNER_RESOURCES '):
            row = json.loads(line.removeprefix(b'LEAN_RUNNER_RESOURCES '))
            readings.append({key: row[key] for key in ('disk_available_bytes', 'disk_total_bytes', 'cpus')})
    require(bool(readings) == (role == 'release'), 'measure scope differs')
    return dict(
        host_revision=revision, target=cfg['lane'], variant=variant, role=role,
        source=dict(action=action, step=step_id, document_sha256=digest(path.read_bytes()),
                    shell_argv=command, tools_source=pin['source_sha'],
                    files_sha256={name: digest((host / name).read_bytes()) for name in
                                  (DIAGNOSTICS, MEASURE, 'Makefile', RELEASE_RUN, COMPAT_RUN, PREPARE,
                                   'tools/lean-inspector/native.py',
                                   'tools/scripts/workflow/judge-lean-producer.sh',
                                   'tools/scripts/worktree/lean-git/git')},
                    supervisor=provenance),
        controlled_exit=exit_code, shell_exit=status, outputs=expected_outputs,
        timeout=False, signal=None, cwd=str(host), deadline=deadline,
        child=steps, orphan_alive_at_ready=True, orphan_alive_after_return=False,
        scratch_exists_after_return=False, unrelated_survived=True,
        streams=dict(stdout=dict(bytes=out_count, sha256=digest(out)),
                     stderr=dict(bytes=err_count, sha256=digest(err)), markers=markers),
        resource=resource[0].decode(), measure=readings,
        chain=check_chain(root, config, role, variant, program, steps),
    )


def comparison(row):
    return {key: row[key] for key in ('controlled_exit', 'shell_exit', 'outputs', 'timeout', 'signal',
                                      'scratch_exists_after_return', 'orphan_alive_after_return',
                                      'unrelated_survived')} | {
        'markers': row['streams']['markers'],
        'leaves': [item['leaf'] for item in row['child']],
        'deadline_present': [item['deadline_present'] for item in row['child']],
        'private_run_modes': [item['run_mode'] for item in row['child']],
        'resource_role': row['resource'].split()[1],
        'disk_scans_selected_host': all(argv == ['-Pk', row['cwd']] for argv in row['chain']['disk']),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('candidate', 'host-repo', 'tools-repo', 'output', 'temp-root'):
        parser.add_argument(f'--{name}', type=Path, required=True)
    for name in ('assets', 'upstream-repo'):
        parser.add_argument(f'--{name}', type=Path)
    parser.add_argument('--landing', required=True)
    parser.add_argument('--upstream-landing')
    parser.add_argument('--live-helper', type=Path, default=HERE / 'live-contract.py')
    parser.add_argument('--variant', choices=['base', 'candidate', 'rollback', 'landing'], action='append')
    args = parser.parse_args()
    args.variant = args.variant or ['base', 'candidate', 'rollback', 'landing']
    require(len(set(args.variant)) == len(args.variant), 'variant selected twice')
    args.helpers = runpy.run_path(str(args.live_helper.resolve()))
    require(sys.version_info >= (3, 12) and sys.platform in ['linux', 'darwin'],
            'qualification requires Python 3.12+ on Linux or macOS')
    cfg = json.loads(args.candidate.read_bytes())
    refs = dict(base=cfg['base'], candidate=cfg['head'], rollback=cfg['rollback'], landing=args.landing)
    lineage = verify_lineage(args, cfg)
    args.temp_root.mkdir(parents=True, exist_ok=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    report = dict(system=platform.system(), arch=platform.machine(), lane=cfg['lane'],
                  refs=refs, lineage=lineage, cases={}, comparisons={})
    for variant in args.variant:
        for role in ACTIONS:
            for exit_code in (0, 37):
                key = f'{variant}/{role}/{exit_code}'
                with tempfile.TemporaryDirectory(prefix='caller-flow-', dir=args.temp_root.resolve()) as td:
                    report['cases'][key] = case(args, cfg, refs[variant], variant, role, exit_code, Path(td))
                save(args.output, report)
                print(f'{cfg["lane"]} {key} passed', flush=True)
    for role in ACTIONS:
        for exit_code in (0, 37):
            rows = {variant: comparison(report['cases'][f'{variant}/{role}/{exit_code}'])
                    for variant in args.variant}
            require(all(value == next(iter(rows.values())) for value in rows.values()),
                    f'caller behavior differs across variants for {role}/{exit_code}')
            report['comparisons'][f'{role}/{exit_code}'] = dict(variants=list(rows), matched=len(rows) > 1)
    save(args.output, report)


if __name__ == '__main__':
    if sys.argv[1:2] == ['shim']:
        raise SystemExit(instrument(Path(sys.argv[2]), sys.argv[3], sys.argv[4:]))
    main()
