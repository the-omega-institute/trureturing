#!/usr/bin/env python3
"""Bound the compiler leaf of the exact checkpoint Node entry, offline."""
import argparse
import base64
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
import shutil
import signal
import stat
import subprocess
import sys
import tarfile
import tempfile
import time
import tomllib
import zipfile

HERE = Path(__file__).resolve().parent
API = 'tools/scripts/worktree/lean_compile_layers.py'
ACTION = '.github/actions/lean-compile-checkpoint'
MEASURE = '.github/actions/lean-compile-layer/measure.sh'
LEGACY = 'tools/scripts/report/report-supervisor.sh'
PROGRESS = '.github/actions/lean-report-compile-checkpoint/progress.py'
SUPERVISOR = 'trureturing-report-supervisor'
CACHE = 'trureturing-compiler-cache'
TARGETS = ['D5.LayerFixtureFourth', 'D5Checks.CompareLocalDecls']
CASES = ('success', 'nonzero', 'timeout', 'signal')
VARIANTS = ('base', 'landing', 'rollback')
MARKERS = {'stdout': b'NODE_COMPILER_WORKER_STDOUT\x00\xff\n',
           'stderr': b'NODE_COMPILER_WORKER_STDERR\x00\xfe\n'}


class FixtureError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise FixtureError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def save(path, value):
    tmp = path.with_suffix('.tmp')
    tmp.write_text(json.dumps(value, indent=2) + '\n')
    tmp.chmod(0o600)
    tmp.replace(path)


def git(repo, *args):
    # Suppress diagnostics even for missing objects. Input repositories are local.
    try:
        return subprocess.check_output(['git', '--no-replace-objects', '-C', str(repo), *args],
                                       stderr=subprocess.DEVNULL, timeout=30,
                                       env={'PATH': os.environ['PATH'], 'GIT_NO_LAZY_FETCH': '1',
                                            'GIT_CONFIG_NOSYSTEM': '1', 'GIT_CONFIG_GLOBAL': os.devnull})
    except subprocess.CalledProcessError as error:
        raise FixtureError(f"Git {args[0]} failed in {Path(repo).name} (exit {error.returncode}), source {args[1:]}") from None


def show(repo, revision, path):
    return git(repo, 'show', f'{revision}:{path}')


def ancestry(stop):
    """Only inspect the owned chain as far as the known Node process."""
    rows = []
    pid = os.getpid()
    while pid > 1:
        out = subprocess.check_output(['ps', '-ww', '-p', str(pid), '-o', 'ppid=',
                                       '-o', 'pgid=', '-o', 'stat=', '-o', 'command='],
                                      stderr=subprocess.DEVNULL, text=True, timeout=5)
        ppid, pgid, status, command = out.strip().split(None, 3)
        row = dict(pid=pid, ppid=int(ppid), pgid=int(pgid), status=status, command=command)
        if sys.platform == 'linux':
            row['argv'] = [os.fsdecode(arg) for arg in
                           Path(f'/proc/{pid}/cmdline').read_bytes().rstrip(b'\0').split(b'\0')]
        rows.append(row)
        if pid == stop:
            return rows
        pid = int(ppid)
    raise RuntimeError('worker ancestry did not reach Node')


def worker(args):
    env = os.environ
    root = Path(env['SUPERVISOR_PROBE_EVIDENCE'])
    expected = [API, 'build', '--stage', env['STAGE'], '--artifacts',
                str(Path(env['RUNNER_TEMP']) / 'lean-compile'), '--target', *TARGETS]
    require(args == expected, 'unexpected compiler worker argv')
    require(not (root / 'owned.json').exists(), 'unexpected repeated live compiler worker')
    scratch = Path(env['TMPDIR'])
    parent = scratch.parent
    chain = ancestry(read(root / 'node-pid.json')['pid'])
    # Each process records its own receipt before returning to default signal behavior.
    def on_signal(number, _):
        path = root / f'signal-{os.getpid()}.json'
        save(path, dict(pid=os.getpid(), signal=number, observed_at=time.time()))
        signal.signal(number, signal.SIG_DFL)
        os.kill(os.getpid(), number)
    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        signal.signal(sig, on_signal)
    # Reuse the preceding checkpoint fixture's detached descendant pattern.
    rx, tx = os.pipe()
    intermediate = os.fork()
    if intermediate == 0:
        os.setsid()
        nested = os.fork()
        if nested:
            os._exit(0)
        os.close(rx)
        null = os.open(os.devnull, os.O_RDWR)
        for fd in (0, 1, 2):
            os.dup2(null, fd)
        os.close(null)
        os.write(tx, str(os.getpid()).encode() + b'\n')
        os.close(tx)
        signal.pause()
        os._exit(0)
    os.close(tx)
    os.waitpid(intermediate, 0)
    with os.fdopen(rx, 'rb') as pipe:
        orphan = int(pipe.readline())
    facts = dict(worker=os.getpid(), orphan=orphan, scratch=str(scratch))
    save(root / 'owned.json', facts)
    save(root / 'worker.json', facts | dict(
        argv=args, python=sys.executable, cwd=str(Path.cwd()), chain=chain,
        scratch_mode=oct(stat.S_IMODE(scratch.stat().st_mode)),
        private_parent_mode=oct(stat.S_IMODE(parent.stat().st_mode)),
        scratch_owner=scratch.stat().st_uid, parent_owner=parent.stat().st_uid, uid=os.getuid(),
        outer_deadline=int(env['PREFLIGHT_DEADLINE_AT']) if 'PREFLIGHT_DEADLINE_AT' in env else None,
        build_budget=int(env['STRATALINT_BUILD_TIMEOUT_SECONDS']), ready_at=time.time()))
    for fd, name in ((1, 'stdout'), (2, 'stderr')):
        os.write(fd, MARKERS[name])
    mode = env['NODE_FIXTURE_CASE']
    if mode == 'signal':
        # A fixed workload interval permits sampling before external TERM.
        time.sleep(1.5)
    with (root / 'ready').open('w') as fifo:
        fifo.write('ready\n')
    if mode in ('timeout', 'signal'):
        signal.pause()
        raise RuntimeError('worker unexpectedly woke')
    # Stay alive for the supervisor to take a real resource sample.
    time.sleep(1.5)
    code = 0 if mode == 'success' else 37
    save(root / 'worker-exit.json', dict(pid=os.getpid(), code=code))
    return code


def shim():
    args = sys.argv[2:]
    if args[:2] == [API, 'build']:
        return worker(args)
    os.execv(sys.executable, [sys.executable, *args])


def proof(directory):
    """Resolve the existing accepted save/restore evidence against its actual bytes."""
    accepted = read(directory / 'accepted.json')
    module = read(directory / 'module.json')
    cfg = read(directory / 'config.json')
    want = {name.removeprefix('.lake/build/'): entry['sha256']
            for name, entry in module['files'].items()}
    require(len(want) == 7, 'checkpoint fixture file count')
    for entry in module['files'].values():
        require(digest(base64.b64decode(entry['bytes'])) == entry['sha256'], 'module digest')
    first, second = accepted['attempts']
    require(set(first) == set(second) and len(first) == 4, 'two-attempt matrix')
    rows = {}
    for name, row in first.items():
        later = second[name]
        require(all(row[key] == later[key] for key in ('artifact', 'digest', 'host', 'stage')),
                'same-job artifact identity changed')
        archive = directory / 'attempt-1' / ('payload-' + row['stage'] + '.zip')
        require('sha256:' + digest(archive.read_bytes()) == row['digest'], 'artifact ZIP digest')
        with zipfile.ZipFile(archive) as z:
            manifest = json.loads(z.read('manifest.json'))
            payload = z.read('outputs.tar.gz')
        require(manifest['sha256'] == digest(payload) and manifest['groups'] == 1
                and manifest['files'] == 7, 'checkpoint payload manifest')
        require(manifest['identity']['GITHUB_RUN_ID'] == str(accepted['run']['id']),
                'checkpoint run mismatch')
        with tarfile.open(fileobj=io.BytesIO(payload)) as tar:
            observed = {m.name.removeprefix('./').removeprefix('.lake/build/'):
                        digest(tar.extractfile(m).read()) for m in tar.getmembers() if m.isfile()}
        require(observed == want, 'checkpoint payload file digest')
        a = read(directory / 'attempt-1' / 'evidence' / f'probe-evidence-{name}-1' / 'probe.json')
        b = read(directory / 'attempt-2' / 'evidence' / f'probe-evidence-{name}-2' / 'probe.json')
        require(a['artifact'] == b['artifact'] == row['artifact']
                and a['host'] == b['host'] == row['host']
                and a['stage'] == b['stage'] == row['stage']
                and not any(a['before_save'].values())
                and len(b['restored']) == 7 and all(b['restored'].values())
                and set(b['restored']) == set(module['files']), 'checkpoint restore receipts')
        rows[name] = dict(artifact=row['artifact'], digest=row['digest'], host=row['host'],
                          stage=row['stage'], before_save=a['before_save'],
                          restored=b['restored'], payload_sha256=manifest['sha256'])
    return dict(run=accepted['run'], source=cfg['source'], prior=cfg['prior'], rows=rows)


def isolated_env(root, host):
    # Explicitly admit only executable search paths and fixture coordinates.
    # No Actions runtime environment or credential is inherited.
    env = {'PATH': str(root / 'bin') + os.pathsep + os.environ['PATH'],
           'LC_ALL': 'C', 'PYTHONDONTWRITEBYTECODE': '1', 'GIT_CONFIG_NOSYSTEM': '1',
           'GIT_NO_LAZY_FETCH': '1', 'HOME': str(root / 'home'),
           'GIT_CONFIG_GLOBAL': os.devnull, 'GIT_NO_REPLACE_OBJECTS': '1',
           'GITHUB_WORKSPACE': str(host), 'GITHUB_REPOSITORY': 'fixture/compiler-checkpoint',
           'GITHUB_REF': 'refs/heads/fixture', 'GITHUB_RUN_ID': '17', 'GITHUB_RUN_ATTEMPT': '1',
           'RUNNER_OS': 'macOS' if sys.platform == 'darwin' else 'Linux',
           'RUNNER_ARCH': 'ARM64', 'RUNNER_TEMP': str(root / 'runner'),
           'TMPDIR': str(root / 'runner'), 'STRATALINT_SUPERVISOR_ROOT': str(root / 'state'),
           'MISE_DATA_DIR': str(root / 'mise-data'), 'MISE_CACHE_DIR': str(root / 'mise-cache'),
           'MISE_STATE_DIR': str(root / 'mise-state'), 'MISE_CONFIG_DIR': str(root / 'mise-config'),
           'MISE_GLOBAL_CONFIG_FILE': str(root / 'mise-config/mise.toml'),
           'MISE_TRUSTED_CONFIG_PATHS': str(host), 'MISE_CEILING_PATHS': str(root),
           'MISE_YES': '1', 'MISE_OFFLINE': '1', 'MISE_GITHUB_ATTESTATIONS': '0',
           'XDG_CONFIG_HOME': str(root / 'mise-config'), 'XDG_CACHE_HOME': str(root / 'mise-cache'),
           'XDG_DATA_HOME': str(root / 'mise-data'), 'XDG_STATE_HOME': str(root / 'mise-state'),
           'GITHUB_SHA': '', 'LEAN_LAYER_TARGETS': ' '.join(TARGETS)}
    for path in ('bin', 'runner', 'state', 'home', 'mise-config', 'mise-cache', 'mise-state', 'mise-data'):
        (root / path).mkdir(mode=0o700)
    (root / 'mise-config/mise.toml').touch()
    return env


def install_pin(args, host, env, tool, profile):
    raw = (host / profile).read_bytes()
    spec = tomllib.loads(raw.decode())['tools']['http:' + tool]
    platform_key = ('macos' if sys.platform == 'darwin' else 'linux') + '-arm64'
    entry = spec['platforms'][platform_key]
    checksum = entry['checksum'].removeprefix('sha256:')
    require(re.fullmatch('[0-9a-f]{64}', checksum), 'invalid archive digest')
    archive = args.assets / (checksum + '.tar.gz')
    require(archive.is_file() and digest(archive.read_bytes()) == checksum, 'missing or wrong pinned archive')
    install = Path(env['MISE_DATA_DIR']) / 'installs' / ('http-' + tool) / spec['version']
    install.mkdir(parents=True)
    with tarfile.open(archive) as tar:
        if spec['strip_components'] == 0:
            tar.extractall(install, filter='data')
        else:
            require(spec['strip_components'] == 1, 'unexpected archive strip count')
            for member in tar.getmembers():
                name = member.name.split('/', 1)
                if len(name) == 2 and name[1]:
                    member.name = name[1]
                    tar.extract(member, install, filter='data')
    binary = install / spec['bin_path'] / (SUPERVISOR if tool == SUPERVISOR else 'trureturing-compiler-publication')
    require(binary.is_file() and os.access(binary, os.X_OK), 'pinned executable missing')
    selected = subprocess.check_output(['mise', '-C', str(Path(profile).parent), 'which',
                                        binary.name, '--tool', 'http:' + tool],
                                       cwd=host, env=env, stderr=subprocess.DEVNULL, timeout=20)
    require(Path(os.fsdecode(selected).strip()).resolve() == binary.resolve(), 'mise selected wrong executable')
    identity = dict(pin_sha256=digest(raw), source=raw.splitlines()[0].decode(),
                    version=spec['version'], archive_sha256=checksum,
                    binary_sha256=digest(binary.read_bytes()), binary=str(binary))
    if tool == SUPERVISOR:
        identity['support_sha256'] = digest((install / LEGACY).read_bytes())
    return identity


def materialize(args, cfg, revision, variant, root):
    host = root / 'host'
    host.mkdir()
    paths = [f'{ACTION}/run.mjs', f'{ACTION}/bootstrap.mjs', f'{ACTION}/action.yml',
             f'{ACTION}/package.json', f'{ACTION}/package-lock.json', MEASURE, PROGRESS,
             'lean-toolchain', 'lake-manifest.json', 'Meta/tools-release.json']
    source = show(args.host_repo, revision, paths[0])
    if b'from \'./progress.mjs\'' in source:
        paths.extend([f'{ACTION}/progress.mjs', 'Meta/compile-progress/mise.toml'])
    if variant != 'base':
        paths.append(cfg['profile'])
    hashes = {}
    for name in paths:
        data = show(args.host_repo, revision, name)
        dest = host / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
        hashes[name] = digest(data)
    pin = read(host / 'Meta/tools-release.json')
    require(pin == cfg['aggregate'], 'aggregate pin mismatch')
    if args.tools_repo:
        # Only the exact aggregate scripts are needed by the legacy caller/progress path.
        archive = git(args.tools_repo, 'archive', '--format=tar', pin['source_sha'], '--', 'tools/scripts')
        with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
            tar.extractall(host, filter='data')
        for name in (LEGACY, API, 'tools/scripts/lib/resource-observation-lib.sh'):
            hashes[name] = digest((host / name).read_bytes())
    else:
        require(variant != 'base' and b'from \'./progress.mjs\'' in source,
                'aggregate scripts are required for this caller')
    env = isolated_env(root, host)
    env['GITHUB_SHA'] = revision
    for command in (['git', 'init', '-q'], ['git', 'update-ref', '--no-deref', 'HEAD', revision]):
        if command[1] == 'update-ref':
            objects = Path(os.fsdecode(git(args.host_repo, 'rev-parse', '--path-format=absolute',
                                           '--git-path', 'objects')).strip())
            (host / '.git/objects/info/alternates').write_text(str(objects) + '\n')
        subprocess.run(command, cwd=host, env=env, check=True, stdout=subprocess.DEVNULL,
                       stderr=subprocess.DEVNULL, timeout=20)
    require(git(host, 'rev-parse', 'HEAD').decode().strip() == revision, 'host commit identity')
    (host / '.lake/build').mkdir(parents=True)
    packages = {}
    if variant != 'base':
        packages['supervisor'] = install_pin(args, host, env, SUPERVISOR, cfg['profile'])
        source_id = cfg['prior'] if variant == 'rollback' else cfg['source']
        require(packages['supervisor']['source'] == '# Source ' + source_id, 'supervisor source mismatch')
    if (host / 'Meta/compile-progress/mise.toml').exists():
        packages['progress'] = install_pin(args, host, env, CACHE, 'Meta/compile-progress/mise.toml')
    # Run the exact run.mjs directly, as bootstrap would after npm ci. The
    # empty-history transport boundary has no download/upload in these cases.
    modules = host / ACTION / 'node_modules'
    artifact = modules / '@actions/artifact'
    artifact.mkdir(parents=True)
    (artifact / 'package.json').write_text('{"type":"module","exports":"./index.mjs"}\n')
    (artifact / 'index.mjs').write_text("""import {appendFileSync} from 'node:fs';
function reject(operation) {
  appendFileSync(process.env.NODE_FIXTURE_EVENTS,
    JSON.stringify({kind: 'unexpected-artifact-operation', operation}) + '\\n');
  throw Error('Unexpected artifact operation');
}
export class DefaultArtifactClient {
  async downloadArtifact() { reject('download'); }
  async uploadArtifact() { reject('upload'); }
}
""")
    # No inherited GitHub CLI or remote access. Accept exactly the production
    # read-only empty-history request and reject any other use.
    gh = root / 'bin/gh'
    gh.write_text("""#!/bin/sh
test "$#" = 4 && test "$1" = api && test "$2" = --paginate && test "$3" = --slurp &&
test "$4" = 'repos/fixture/compiler-checkpoint/actions/runs/17/artifacts?per_page=100' || exit 97
printf '[{"artifacts":[]}]\\n'
""")
    gh.chmod(0o700)
    import shlex
    py = root / 'bin/python3'
    py.write_text('#!/bin/sh\nexec ' + shlex.quote(sys.executable) + ' -B ' +
                  shlex.quote(str(Path(__file__).resolve())) + ' shim "$@"\n')
    py.chmod(0o700)
    return host, env, hashes, pin, packages


def stream_summary(raw, channel, stage):
    # The only persisted byte content is known fixture markers and allowlisted
    # product outcome/resource fields. Never persist unrestricted process logs.
    marker_counts = {name: raw.count(marker) for name, marker in MARKERS.items()}
    resources = []
    pattern = (rb'RESOURCE_OBSERVATION stage=report-supervisor-lean-layer-' + stage.encode()
               + rb' disk_free_kb=(\d+|unknown) fd_soft_limit=(\d+|unknown|unlimited)'
                 rb' fd_peak=(\d+|unknown) rss_peak_kb=(\d+|unknown)')
    for m in re.finditer(pattern, raw):
        fields = ('disk_free_kb', 'fd_soft_limit', 'fd_peak', 'rss_peak_kb')
        resources.append(dict(stage='report-supervisor-lean-layer-' + stage,
                              **{k: v.decode() for k, v in zip(fields, m.groups())}))
    meters = []
    for line in raw.splitlines():
        if line.startswith(b'LEAN_RUNNER_RESOURCES '):
            with suppress(ValueError, TypeError):
                sample = json.loads(line.removeprefix(b'LEAN_RUNNER_RESOURCES '))
                meters.append({k: sample[k] for k in ('unix_seconds', 'disk_available_bytes',
                               'disk_total_bytes', 'cpus', 'next_sample_seconds')
                               if type(sample.get(k)) is int})
    return dict(channel=channel, bytes=len(raw), markers=marker_counts,
                own_marker_hex=MARKERS[channel].hex() if marker_counts[channel] else None,
                resources=resources, meter_samples=meters,
                outer_budget_exhausted=raw.count(b'PREFLIGHT_BUDGET_EXHAUSTED owner=outer-deadline'),
                node_failure_statuses=[m.decode() for m in re.findall(
                    rb'Error: layer compilation failed: (\d+|null)', raw)],
                zero_group_save=raw.count(b'LEAN_REPORT_PROGRESS groups=0 bytes=0'))


def run_case(args, cfg, variant, rev, mode, root, stage):
    host, env, hashes, pin, packages = materialize(args, cfg, rev, variant, root)
    root = root.resolve()
    env.update(STAGE=stage, NODE_FIXTURE_CASE=mode, NODE_FIXTURE_EVENTS=str(root / 'events.jsonl'),
               SUPERVISOR_PROBE_EVIDENCE=str(root), SUPERVISOR_PROBE_PYTHON=sys.executable,
               SUPERVISOR_PROBE_DRIVER=str(args.checkpoint_proof_dir / 'exercise.py'),
               SUPERVISOR_MODULE_FIXTURE=str(args.checkpoint_proof_dir / 'module.json'))
    # Allow a live budget at admission. Node independently supplies its normal
    # 900-second per-round timeout, which remains visible at the worker.
    if mode == 'timeout':
        env['PREFLIGHT_DEADLINE_AT'] = str(int(time.time()) + args.outer_seconds)
    argv = ['node', '--require', str(args.checkpoint_proof_dir / 'observe-save.cjs'),
            '--require', str(HERE / 'observe-node.cjs'), str(host / ACTION / 'run.mjs')]
    helpers = args.helpers
    signal_sent = None
    started = time.monotonic()
    watchdog_deadline = started + args.watchdog_seconds
    with helpers['ready_fifo'](root / 'ready') as fifo:
        proc = subprocess.Popen(argv, cwd=host, env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
        save(root / 'node-pid.json', dict(pid=proc.pid))
        try:
            # Drain both streams while waiting for the worker's readiness or
            # for the single Node completion event. No status polling.
            from threading import Thread
            rd, wr = os.pipe()
            result = {}
            def collect():
                try:
                    result['streams'] = proc.communicate()
                finally:
                    os.write(wr, b'x')
            waiter = Thread(target=collect, daemon=True)
            waiter.start()
            watchdog_expired = False
            try:
                readable, _, _ = select.select([fifo, rd], [], [],
                                                 max(0, watchdog_deadline - time.monotonic()))
                if fifo in readable:
                    require(os.read(fifo, 4096) == b'ready\n', 'invalid worker readiness')
                    facts = read(root / 'owned.json')
                    if mode == 'signal':
                        os.kill(facts['worker'], signal.SIGTERM)
                        signal_sent = dict(sender=os.getpid(), recipient=facts['worker'], signal='SIGTERM')
                if rd not in readable:
                    readable, _, _ = select.select([rd], [], [],
                                                     max(0, watchdog_deadline - time.monotonic()))
                watchdog_expired = rd not in readable
                if watchdog_expired:
                    # This is a fixture watchdog, not a product timeout.
                    # Kill only the private process group and known detached children.
                    with suppress(ProcessLookupError):
                        os.killpg(proc.pid, signal.SIGKILL)
                    if (root / 'owned.json').exists():
                        owned = read(root / 'owned.json')
                        for pid in (owned['worker'], owned['orphan']):
                            if helpers['ran'](pid):
                                with suppress(ProcessLookupError):
                                    os.kill(pid, signal.SIGKILL)
                waiter.join(timeout=10)
                require(not waiter.is_alive() and 'streams' in result, 'Node stream completion unavailable')
                out, err = result['streams']
            finally:
                os.close(rd)
                os.close(wr)
            worker_facts = read(root / 'worker.json') if (root / 'worker.json').exists() else None
            all_events = [json.loads(line) for line in (root / 'events.jsonl').read_text().splitlines()] \
                if (root / 'events.jsonl').exists() else []
            raw = [row for row in all_events if row['kind'] == 'exit']
            streams = {n: stream_summary(data, n, stage) for n, data in [('stdout', out), ('stderr', err)]}
            cleanup = {}
            signals = []
            if worker_facts:
                facts = read(root / 'owned.json')
                cleanup = dict(worker_alive=helpers['ran'](facts['worker']),
                               orphan_alive=helpers['ran'](facts['orphan']),
                               scratch_present=Path(facts['scratch']).exists(),
                               scratch_parent_present=Path(facts['scratch']).parent.exists())
                cleanup['launcher_ancestor_alive'] = any(helpers['ran'](entry['pid'])
                                                        for entry in worker_facts['chain'][1:-1])
                for pid in (facts['worker'], facts['orphan']):
                    path = root / f'signal-{pid}.json'
                    if path.exists():
                        signals.append(read(path))
            row = dict(variant=variant, revision=rev, case=mode, stage=stage,
                       source_hashes=hashes, aggregate=pin, packages=packages,
                       node=dict(argv=argv, pid=proc.pid, returncode=proc.returncode),
                       child_exits=raw, events=all_events, worker=worker_facts,
                       worker_exit=read(root / 'worker-exit.json') if (root / 'worker-exit.json').exists() else None,
                       signals=signals, sent_signal=signal_sent, streams=streams, cleanup=cleanup,
                       worker_error=read(root / 'worker-error.json') if (root / 'worker-error.json').exists() else None,
                       fixture_watchdog_expired=watchdog_expired,
                       source_verified_after=all(digest((host / name).read_bytes()) == expected
                                                 for name, expected in hashes.items()),
                       before_save=read(root / 'before-save.json') if (root / 'before-save.json').exists() else None,
                       seconds=round(time.monotonic()-started, 3))
            row['mapped'] = dict(node_exit=proc.returncode, failure_statuses=streams['stderr']['node_failure_statuses'],
                                 saved_locally=any(event['kind'] == 'progress-return' and event['op'] == 'save'
                                                    for event in all_events),
                                 empty_checkpoint=bool(streams['stdout']['zero_group_save']),
                                 artifact_upload_attempted=any(event['kind'] == 'unexpected-artifact-operation'
                                                               and event['operation'] == 'upload'
                                                               for event in all_events))
            return row
        finally:
            # Inspect cleanup before emergency repair. If a failed case leaves a
            # child behind, terminate only the known fixture-owned PIDs.
            if proc.returncode is None:
                with suppress(ProcessLookupError):
                    os.killpg(proc.pid, signal.SIGKILL)
                proc.wait(timeout=10)
            if (root / 'owned.json').exists():
                facts = read(root / 'owned.json')
                chain = read(root / 'worker.json')['chain'] if (root / 'worker.json').exists() else []
                pids = [facts['worker'], facts['orphan'], *[entry['pid'] for entry in chain[1:-1]]]
                for pid in pids:
                    if helpers['ran'](pid):
                        with suppress(ProcessLookupError):
                            os.kill(pid, signal.SIGKILL)


def qualification(row):
    failures = []
    def check(condition, label):
        if not condition:
            failures.append(label)
    worker = row['worker']
    check(not row['fixture_watchdog_expired'], 'fixture watchdog did not intervene')
    check(row['source_verified_after'], 'production source bytes preserved')
    check(worker is not None, 'worker reached')
    if worker:
        check(worker['scratch_owner'] == worker['uid'] == worker['parent_owner']
              and int(worker['scratch_mode'], 8) & 0o700 == 0o700
              and worker['private_parent_mode'] == '0o700', 'private scratch')
        check(not any(row['cleanup'].values()), 'supervisor child and scratch cleanup')
        check(worker['build_budget'] == 900, 'Node supplied original budget')
        launches = [event for event in row['events'] if event['kind'] == 'spawn']
        check(bool(launches) and launches[0]['pid'] in [p['pid'] for p in worker['chain']],
              'Node launcher is an observed ancestor')
        check(worker['chain'][-1]['pid'] == row['node']['pid'], 'observed Node ancestry')
        supervisor = row['packages'].get('supervisor')
        if supervisor:
            check(launches and supervisor['binary'] in launches[0]['argv'], 'pinned launcher argv')
        else:
            check(launches and LEGACY in launches[0]['argv'], 'aggregate launcher argv')
    for name, stream in row['streams'].items():
        check(stream['markers'][name] == 1 and
              stream['markers']['stderr' if name == 'stdout' else 'stdout'] == 0,
              f'{name} marker delivery')
    samples = row['streams']['stderr']['resources']
    check(bool(samples) and any(s['fd_peak'].isdigit() and int(s['fd_peak']) > 0
                               and s['rss_peak_kb'].isdigit() and int(s['rss_peak_kb']) > 0
                               for s in samples), 'positive attributable resource sample')
    check(len(row['streams']['stdout']['resources']) == 0, 'resource stream')
    exits = [(e['status'], e['signal']) for e in row['child_exits']]
    mapped = row['mapped']
    mode = row['case']
    check(not any(e['kind'] == 'unexpected-artifact-operation' for e in row['events']),
          'no artifact transport invoked')
    if mode == 'success':
        check(exits == [(0, None)] and mapped['node_exit'] == 0, 'normal Node outcome')
        check(row['worker_exit'] is not None and row['worker_exit']['code'] == 0, 'worker exit 0')
    elif mode == 'nonzero':
        check(exits == [(37, None)] and mapped['node_exit'] == 1
              and mapped['failure_statuses'] == ['37'], 'nonzero Node mapping')
        check(row['worker_exit'] is not None and row['worker_exit']['code'] == 37, 'worker exit 37')
    elif mode == 'signal':
        received = row['sent_signal']
        check(received is not None and any(s['pid'] == received['recipient'] and s['signal'] == signal.SIGTERM
                                           for s in row['signals']), 'observed worker SIGTERM')
        check(len(exits) == 1 and exits[0] != (0, None) and mapped['node_exit'] != 0,
              'signaled worker failure')
        if exits:
            status = str(exits[0][0]) if exits[0][0] is not None else 'null'
            check(mapped['failure_statuses'] == [status], 'Node signal status mapping')
    elif mode == 'timeout':
        check(worker is not None and worker['outer_deadline'] is not None
              and worker['ready_at'] < worker['outer_deadline'], 'live outer budget')
        check(bool(exits) and exits[0] == (124, None), 'raw supervisor timeout')
        check(row['streams']['stderr']['outer_budget_exhausted'] >= 1, 'outer deadline owner')
        check(mapped['saved_locally'] and mapped['empty_checkpoint'] and
              row['before_save'] is not None and not any(row['before_save'].values()),
              'empty checkpoint save after cleanup')
        check(len(exits) == 2 and exits[1] != (0, None) and mapped['node_exit'] != 0,
              'retry after outer budget expiration')
        if len(exits) == 2:
            status = str(exits[1][0]) if exits[1][0] is not None else 'null'
            check(mapped['failure_statuses'] == [status], 'Node timeout retry mapping')
    if mode != 'timeout':
        check(not mapped['saved_locally'], 'no checkpoint save outside timeout')
    return failures


def lineage(args, cfg):
    repo = args.host_repo
    refs = dict(base=cfg['historical'], landing=args.landing, rollback=cfg['rollback'])
    for ref in [*refs.values(), cfg['head'], cfg['base']]:
        require(re.fullmatch(r'[a-f0-9]{40}', ref), 'full revision required')
        require(git(repo, 'rev-parse', ref + '^{commit}').decode().strip() == ref, 'missing revision')
    parents = {key: git(repo, 'show', '-s', '--format=%P', ref).decode().split()
               for key, ref in refs.items()}
    require(parents['rollback'] == [cfg['head']], 'rollback parent mismatch')
    require(len(parents['landing']) == 2 and parents['landing'][1] == cfg['head'], 'landing parent mismatch')
    require(git(repo, 'diff', '--name-only', cfg['head'], refs['rollback']).decode().splitlines()
            == [cfg['profile']], 'rollback is not a one-pin change')
    for path in (f'{ACTION}/run.mjs', MEASURE, PROGRESS, cfg['profile']):
        require(show(repo, cfg['head'], path) == show(repo, refs['landing'], path),
                'landing changed caller or pin')
    return refs, parents


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('candidate', 'host-repo', 'assets', 'temp-root', 'output', 'checkpoint-proof-dir', 'live-helper'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--landing', required=True)
    parser.add_argument('--tools-repo', type=Path)
    parser.add_argument('--variant', choices=VARIANTS, action='append')
    parser.add_argument('--case', choices=CASES, action='append')
    parser.add_argument('--stage', choices=('common', '0', '1', '2', '3'))
    parser.add_argument('--outer-seconds', type=int, default=18)
    parser.add_argument('--watchdog-seconds', type=int, default=90)
    args = parser.parse_args()
    for name, value in vars(args).items():
        if isinstance(value, Path):
            setattr(args, name, value.resolve())
    require(sys.version_info >= (3, 12) and sys.platform in ('darwin', 'linux')
            and platform.machine() in ('arm64', 'aarch64'), 'requires Python 3.12+ and ARM64 Linux/macOS')
    require(5 <= args.outer_seconds < args.watchdog_seconds - 10, 'outer budget/watchdog range')
    args.variant = args.variant or list(VARIANTS)
    args.case = args.case or list(CASES)
    require(len(set(args.variant)) == len(args.variant) and len(set(args.case)) == len(args.case),
            'duplicate selection')
    cfg = read(args.candidate)
    refs, parents = lineage(args, cfg)
    prior = proof(args.checkpoint_proof_dir)
    require(prior['prior'] == cfg['prior'] and prior['source'] == cfg['source'], 'prior proof source mismatch')
    args.helpers = runpy.run_path(str(args.live_helper))
    stage = args.stage or ({'fixed': '1', 'dev': '3'} if sys.platform == 'darwin' else
                           {'fixed': '0', 'dev': '2'})[cfg['lane']]
    args.temp_root.mkdir(parents=True, exist_ok=True)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    report = dict(lane=cfg['lane'], os=platform.system(), arch=platform.machine(), stage=stage,
                  refs=refs, parents=parents, checkpoint_proof=prior,
                  input_hashes={name: digest((args.checkpoint_proof_dir / name).read_bytes())
                                for name in ('exercise.py', 'controller.py', 'action.cjs', 'action.yml',
                                             'observe-save.cjs', 'accepted.json', 'module.json')},
                  transport='empty local artifact history; fail-closed SDK import fixture',
                  limits=dict(worker_command=['python3', API, 'build', '--stage', stage, '--artifacts',
                                              '<runner-temp>/lean-compile', '--target', *TARGETS],
                              outer_seconds=args.outer_seconds, watchdog_seconds=args.watchdog_seconds,
                              normal_worker_seconds=1.5, sdk_uploads=0,
                              aggregate_tools_materialized=bool(args.tools_repo)),
                  cases={}, comparisons={})
    for variant in args.variant:
        for mode in args.case:
            key = variant + '/' + mode
            try:
                with tempfile.TemporaryDirectory(prefix='node-caller-', dir=args.temp_root) as folder:
                    report['cases'][key] = row = run_case(args, cfg, variant, refs[variant], mode,
                                                         Path(folder), stage)
                    row['failures'] = qualification(row)
                row['fixture_temp_removed'] = not Path(folder).exists()
            except Exception as exc:
                # Error messages from external commands can include arbitrary
                # environment-derived text. Persist the exception type only.
                report['cases'][key] = {'error_type': type(exc).__name__,
                                       'failures': ['fixture setup or execution failed']}
                if isinstance(exc, FixtureError):
                    # FixtureError checks use static text only.
                    report['cases'][key]['check'] = str(exc)
            save(args.output, report)
            print(f'{cfg["lane"]} {key}: ' +
                  ('failed' if report['cases'][key]['failures'] else 'passed'), flush=True)
    for mode in args.case:
        rows = [report['cases'][v + '/' + mode] for v in args.variant]
        if any(row['failures'] for row in rows):
            report['comparisons'][mode] = dict(matched=False, qualified=False)
            continue
        signatures = [dict(child_exits=[(e['status'], e['signal']) for e in row['child_exits']],
                           scratch_mode=row['worker']['scratch_mode'], private_parent_mode=row['worker']['private_parent_mode'],
                           mapped=row['mapped']) for row in rows]
        report['comparisons'][mode] = dict(matched=len(rows) > 1 and all(s == signatures[0] for s in signatures),
                                           qualified=True, variants=args.variant, observed=signatures)
    report['qualified'] = all(not row['failures'] for row in report['cases'].values())
    report['comparison_complete'] = (set(args.variant) == set(VARIANTS) and set(args.case) == set(CASES)
                                     and all(c['matched'] for c in report['comparisons'].values()))
    save(args.output, report)
    return 0 if report['qualified'] and (len(args.variant) == 1 or
                                        all(c['matched'] for c in report['comparisons'].values())) else 1


if __name__ == '__main__':
    if sys.argv[1:2] == ['shim']:
        try:
            raise SystemExit(shim())
        except Exception as exc:
            if 'SUPERVISOR_PROBE_EVIDENCE' in os.environ:
                root = Path(os.environ['SUPERVISOR_PROBE_EVIDENCE'])
                save(root / 'worker-error.json', {'error_type': type(exc).__name__})
            raise SystemExit(98)
    try:
        raise SystemExit(main())
    except Exception as exc:
        print('fixture failed: ' + type(exc).__name__, file=sys.stderr)
        raise SystemExit(1)
