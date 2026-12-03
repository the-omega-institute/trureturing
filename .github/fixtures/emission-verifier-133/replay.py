#!/usr/bin/env python3
"""Replay the real fixed host entry points with independently released tools."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import traceback

HOST = '134736939e4725bc419512c5b006617282e919c0'
BASE = '27d1c082d8a232aa164ab525744bab6141f3518d'
ROOT = Path.cwd().resolve()
FIXTURE = Path(__file__).resolve().parent
AREA = Path(os.environ['RUNNER_TEMP']) / 'emission-comparison'
PIN = ROOT / 'Meta/tools-release.json'
VERIFIER = ROOT / '.config/mise/conf.d/lean-emission-verifier.toml'
CLI = 'tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll'
SCRIBE = 'tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
PRODUCER = ROOT / 'tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll'
SCRIPT = 'tools/scripts/report/lean-report-input.sh'
CONSUMER = 'tools/scripts/report/report-consumer.sh'
PLANNER = 'tools/scripts/workflow/ci_pr_lean.py'
DOCS = FIXTURE / 'documents.nul'
SUFFIXES = ('', '.sha256', '.input.attestation', '.provenance.json', '.materials.zip')
OLD_ROUTE = b'  SCRIPT_DIRECTORY="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"\n  exec python3 -B'
NEW_ROUTE = b'  if [[ -f "$REPOSITORY/.config/mise/conf.d/lean-emission-verifier.toml" ]]; then\n    exec mise -C "$REPOSITORY" exec http:trureturing-lean-emission -- trureturing-lean-report verify \\\n      --repository "$REPOSITORY" --report "$REPORT" --targets "$TARGETS"\n  fi\n'
ENV = dict(os.environ, STRATALINT_LEAN_PRODUCER_DLL=str(PRODUCER), FULL_BUILD='0',
           STRATALINT_ACCEPT_COLD_BUILD='1', STRATALINT_CACHE_WRITES='false',
           MISE_ACTIVATE_AGGRESSIVE='1', PYTHONDONTWRITEBYTECODE='1')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(data, indent=2, sort_keys=True) + '\n')
    temporary.replace(path)


def sha(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT)


def read_paths(path):
    data = path.read_bytes()
    require(not data or data.endswith(b'\0'), 'unterminated manifest: ' + str(path))
    return [os.fsdecode(item) for item in data.split(b'\0')[:-1]]


def write_paths(path, entries):
    path.write_bytes(b''.join(os.fsencode(entry) + b'\0' for entry in entries))


def command(directory, name, argv, *, expected=(0,), env=None, required=True):
    directory.mkdir(parents=True, exist_ok=True)
    args = list(map(str, argv))
    stdout = directory / (name + '.stdout.log')
    stderr = directory / (name + '.stderr.log')
    with stdout.open('wb') as out, stderr.open('wb') as err:
        status = subprocess.run(args, cwd=ROOT, env=env or ENV, stdout=out, stderr=err).returncode
    result = dict(command=args, exit=status, expected=list(expected), matched=status in expected,
                  stdout=stdout.name, stderr=stderr.name)
    save(directory / (name + '.json'), result)
    print(f'{directory.name}/{name} exit={status} expected={expected}', flush=True)
    if status not in expected:
        print(stderr.read_text(errors='replace')[-6000:], flush=True)
        print(stdout.read_text(errors='replace')[-3000:], flush=True)
    if required:
        require(status in expected, f'{directory.name}/{name} exited {status}; expected {expected}')
    return result, stdout.read_bytes(), stderr.read_bytes()


def archive_members(pin):
    archive = ROOT / 'build/tools-releases' / (pin['sha256'] + '.tar.gz')
    require(sha(archive) == pin['sha256'], 'archive digest mismatch')
    with tarfile.open(archive, 'r:gz') as stream:
        return {member.name: {'sha256': hashlib.sha256(stream.extractfile(member).read()).hexdigest(),
                              'executable': bool(member.mode & 0o100)}
                for member in stream if member.isfile()}


def archive_script(pin):
    archive = ROOT / 'build/tools-releases' / (pin['sha256'] + '.tar.gz')
    with tarfile.open(archive, 'r:gz') as stream:
        return stream.extractfile(SCRIPT).read()


def install_reader():
    spec = importlib.util.spec_from_file_location('host_install_tools', ROOT / '.github/scripts/install-tools.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def setup():
    require(sys.version_info >= (3, 12), 'Python 3.12 or later required')
    require(git('rev-parse', 'HEAD').decode().strip() == HOST, 'unexpected fixed host')
    require(git('rev-parse', 'HEAD^').decode().strip() == BASE, 'unexpected fixed base')
    require(not git('status', '--porcelain', '--untracked-files=normal'), 'checkout must start clean')
    AREA.mkdir()
    original = json.loads(PIN.read_bytes())
    old_blob = git('rev-parse', f'{BASE}:Meta/tools-release.json').decode().strip()
    (AREA / 'original-pin.json').write_bytes(PIN.read_bytes())
    (AREA / 'verifier.toml').write_bytes(VERIFIER.read_bytes())
    version, source, digest, paired_base = (os.environ[name] for name in
        ('TOOLS_TAG', 'TOOLS_SOURCE', 'TOOLS_SHA256', 'PAIRED_HOST_BASE'))
    require(re.fullmatch(r'v[0-9]+\.[0-9]+\.[0-9]+-pr\.133\.[1-9][0-9]*\.g[0-9a-f]{12}', version), 'expected public tools PR 133 preview')
    require(re.fullmatch(r'[0-9a-f]{40}', source) and source.startswith(version.rsplit('.g', 1)[1]), 'full tools source SHA mismatch')
    require(re.fullmatch(r'[0-9a-f]{64}', digest) and digest != original['sha256'], 'distinct public tools digest required')
    require(re.fullmatch(r'[0-9a-f]{40}', paired_base), 'full actual paired host base required')
    installer = install_reader()
    if paired_base == BASE:
        paired_pin, paired_blob = original, old_blob
    else:
        record = installer.api(installer.CONSUMER, f'contents/Meta/tools-release.json?ref={paired_base}')
        require(record['type'] == 'file' and record['encoding'] == 'base64', 'invalid paired base pin record')
        paired_pin = installer.parse_pin(base64.b64decode(record['content']))
        paired_blob = record['sha']
    public_pin = dict(version=version, source_sha=source, sha256=digest, previous_pin=paired_blob)
    # Use the production release verification on the actual predecessor (including CI,
    # Actions publication, exact PR head, base trailer and release digest).
    installer.verify_adopted_source(public_pin, paired_blob, paired_pin, 'pull_request')
    require(installer.contains(original['source_sha'], source), 'public tools source must include fixed original tools source')
    save(AREA / 'public-pair.json', dict(pin=public_pin, host_base=paired_base, predecessor=paired_pin,
                                        fixed_predecessor_blob=old_blob, same_predecessor=paired_blob == old_blob))
    # A fixed-snapshot experiment must bind its historical base archive. Record both
    # coordinates when the release was paired with a newer production predecessor.
    save(AREA / 'candidate-pin.json', {**public_pin, 'previous_pin': old_blob})
    command(AREA, 'install-original', ['make', 'install-tools'])
    command(AREA, 'cache-fixed-base', ['python3', '-I', '-B', '.github/scripts/install-tools.py', '--cache-revision', BASE])


def build_judge(directory):
    command(directory, 'build-judge', ['make', '-C', 'tools', 'dotnet', 'DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj'])
    command(directory, 'build-producer', ['make', '-C', 'tools', 'dotnet', 'DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj'])
    require((ROOT / CLI).is_file() and (ROOT / SCRIBE).is_file() and PRODUCER.is_file(), 'missing actual compiled judge, Scribe or producer')
    save(directory / 'assemblies.json', {str(p): sha(ROOT / p) for p in (CLI, SCRIBE, PRODUCER)})


def expected_projection_roots():
    fixtures = sorted((ROOT / 'Golden/Projection').glob('*.json'))
    roots = {row['source_path'].removesuffix('.lean').replace('/', '.')
             for path in fixtures for row in json.loads(path.read_bytes())['declarations']}
    require(len(roots) == 18, 'fixed projection fixture root inventory changed')
    require(not (ROOT / 'D5/X_Assumptions/AxiomDebt.lean').is_file(), 'unexpected axiom-debt owner')
    return sorted(roots)


def production_plan(directory):
    paths = directory / 'planned-paths.nul'
    plan = directory / 'plan.json'
    command(directory, 'paths', ['mise', '-C', 'Meta/local-ci-paths', 'exec', 'http:chrono-ci', '--',
                                 '/usr/bin/env', '-C', ROOT, 'chrono-ci', 'worktree-paths', BASE, paths])
    command(directory, 'lean-plan', ['python3', PLANNER, paths, '--base', BASE, '--write-plan', plan])
    scope = json.loads(plan.read_bytes())
    require(set(expected_projection_roots()) <= set(scope['targets']), 'required projection roots missing from production plan')
    save(directory / 'scope-evidence.json', dict(raw_paths=read_paths(paths), projection_roots=expected_projection_roots(), scope=scope))
    return scope, paths


def document_roots(directory):
    _, output, _ = command(directory, 'document-roots', ['dotnet', SCRIBE, 'lean-inputs', '--paths-from', DOCS])
    roots = sorted(set(output.decode().split()))
    require(roots and all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", root) for root in roots), 'invalid selected document roots')
    return roots


def plan():
    directory = AREA / 'cache-plan'
    build_judge(directory)
    scope, paths = production_plan(directory)
    roots = document_roots(directory)
    union = {**scope, 'targets': sorted(set(scope['targets']) | set(roots)), 'cache_suites': []}
    save(directory / 'cache-plan.json', union)
    _, output, _ = command(directory, 'cache-targets', ['python3', PLANNER, paths, '--cache-targets',
                           '--read-plan', directory / 'cache-plan.json'])
    require(output.strip(), 'no compiler cache targets')
    (AREA / 'cache-targets.txt').write_bytes(output)


def copy_bundle(report, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    for suffix in SUFFIXES:
        shutil.copyfile(str(report) + suffix, str(target) + suffix)
    return target


def report_details(report):
    provenance = json.loads(Path(str(report) + '.provenance.json').read_bytes())
    return dict(roots=provenance['inputs']['scope']['roots'],
                modules=[row['module'] for row in provenance['inputs']['scope']['modules']],
                bundle_sha256={suffix or 'report': sha(Path(str(report) + suffix)) for suffix in SUFFIXES},
                inputs=provenance['inputs'], module_origins=provenance['module_origins'])


def corrupt_bundle(report, destination):
    bad = copy_bundle(report, destination)
    attestation = Path(str(bad) + '.input.attestation')
    attestation.write_bytes(attestation.read_bytes() + b'corrupt-attestation\n')
    return bad


def validate_current(directory, scope, paths):
    observer = AREA / 'bin/dotnet'
    capture = directory / 'current'
    env = dict(ENV, PATH=str(observer.parent) + os.pathsep + ENV['PATH'],
               EMISSION_REAL_DOTNET=shutil.which('dotnet'), EMISSION_CAPTURE=str(capture))
    result, _, _ = command(directory, 'make-test', ['make', 'test', 'BASE=' + BASE], env=env, required=False)
    require(capture.is_dir() and (capture / 'exit.json').is_file(), 'make test did not reach the real check-current command')
    require(set(read_paths(capture / 'paths.nul')) == set(read_paths(paths)), 'Make changed-path manifest differed from planner')
    args = json.loads((capture / 'argv.json').read_bytes())
    expected_args = [CLI, 'check-current', '--changed-paths-from', args[3], '--scoped-reports-from', args[5]]
    if 'Meta/tools-release.json' in read_paths(paths):
        expected_args += ['--scope-base', BASE]
    require(args == expected_args, 'unexpected real check-current argv')
    reports = list(map(Path, read_paths(capture / 'reports.nul')))
    require(reports, 'real current used no scoped reports')
    details = [report_details(report) for report in reports]
    save(directory / 'current-reports.json', details)
    require(set(scope['targets']) == {root for item in details for root in item['roots']}, 'current report root coverage differs from production plan')
    actual_exit = json.loads((capture / 'exit.json').read_bytes())
    common = ['--changed-paths-from', capture / 'paths.nul', '--scoped-reports-from']
    delta, _, _ = command(directory, 'protected-delta', ['dotnet', CLI, 'check-delta', '--protected-base', BASE,
                        *common, capture / 'reports.nul'], expected=(0, 3), required=False)
    # CI preserves the same manifest and scope-base for the full admission command.
    current_args = ['dotnet', CLI, 'check-current', *common]
    tail = ['--scope-base', BASE] if 'Meta/tools-release.json' in read_paths(paths) else []
    bad = corrupt_bundle(reports[0], directory / 'bad-current/scoped-lean-report.json')
    bad_list = directory / 'bad-current.nul'
    write_paths(bad_list, [bad, *reports[1:]])
    corrupted, out, err = command(directory, 'current-corrupt', [*current_args, bad_list, *tail], expected=(2,), required=False)
    require(corrupted['matched'] and b'INFRASTRUCTURE_FAILURE' in out + err and b'attestation' in (out + err).lower(), 'full current did not reject corrupt attestation for the expected reason')
    empty = directory / 'missing-current.nul'
    empty.write_bytes(b'')
    missing, out, err = command(directory, 'current-missing-roots', [*current_args, empty, *tail], expected=(2,), required=False)
    require(missing['matched'] and b'scoped Lean report is missing roots:' in out + err, 'full current did not reject missing roots')
    return dict(success=result['matched'] and actual_exit == 0 and delta['matched'], report_paths=reports,
                current_args=current_args, current_tail=tail, actual_exit=actual_exit, delta_exit=delta['exit'])


def emit(directory):
    documents = read_paths(DOCS)
    markdown = [path.removesuffix('.scribe.cs') + '.md' for path in documents]
    baseline = {path: (ROOT / path).read_bytes() for path in markdown}
    report = ROOT / '.lake/build/stratalint/scoped-lean-report.json'
    for suffix in SUFFIXES:
        Path(str(report) + suffix).unlink(missing_ok=True)
    for path in markdown:
        (ROOT / path).unlink()
    try:
        result, _, _ = command(directory, 'make-emit', ['make', 'emit', 'BASE=' + BASE, 'PATHS=' + str(DOCS)], required=False)
        generated = {path: sha(ROOT / path) for path in markdown if (ROOT / path).is_file()}
        for path in generated:
            destination = directory / 'markdown' / path
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / path, destination)
        tracked = read_paths_bytes(git('diff', '--name-only', '-z', 'HEAD', '--', 'Blueprint'))
        untracked = read_paths_bytes(git('ls-files', '--others', '--exclude-standard', '-z', '--', 'Blueprint'))
        changed = sorted(set(tracked + untracked))
        equal = all((ROOT / path).is_file() and (ROOT / path).read_bytes() == data for path, data in baseline.items())
        save(directory / 'markdown.json', dict(expected=markdown, generated=generated, changed_blueprint_paths=changed,
                                               committed_bytes_equal=equal, make_exit=result['exit']))
        saved = copy_bundle(report, directory / 'emission/scoped-lean-report.json')
        save(directory / 'emission-report.json', report_details(saved))
        return saved, result['matched'] and set(generated) == set(markdown) and equal and not changed
    finally:
        for path, data in baseline.items():
            (ROOT / path).write_bytes(data)


def read_paths_bytes(data):
    return [os.fsdecode(item) for item in data.split(b'\0') if item]


def shell_cases(directory, report, roots, mode, current):
    requested = ' '.join(roots)
    actual = report_details(report)
    require(actual['roots'] == roots, 'Make emit report roots differ from independent document selection')
    bad = corrupt_bundle(report, directory / 'bad-emission/scoped-lean-report.json')
    incomplete = copy_bundle(report, directory / 'incomplete/scoped-lean-report.json')
    Path(str(incomplete) + '.materials.zip').unlink()
    other = expected_projection_roots()[0]
    require(other not in roots, 'wrong registered root overlaps actual document scope')
    diagnostics = {'corrupt': b'attestation', 'unknown-root': b'registered report modules',
                   'wrong-registered-root': b'stale scoped input/provenance', 'incomplete': b'materials'}
    cases = [('good', report, requested, True), ('corrupt', bad, requested, False),
             ('unknown-root', report, 'D5.ScopedEmissionReplay.Missing', False),
             ('wrong-registered-root', report, other, False), ('incomplete', incomplete, requested, False)]
    for case, artifact, targets, good in cases:
        # bash -x is observational: the real verifier command is executed, including
        # the public alpha.7 mise route or the real bundled Python fallback.
        result, out, err = command(directory, case + '-verify', ['bash', '-x', SCRIPT, 'verify-scoped',
                   '--repository', ROOT, '--report', artifact, '--targets', targets], expected=(0,) if good else (1, 2), required=False)
        trace = err.decode(errors='replace')
        expected_route = 'exec mise -C ' if mode == 'candidate' else 'exec python3 -B '
        require(result['matched'] and expected_route in trace, f'{case}: unexpected verifier result or route')
        if mode == 'candidate':
            require('http:trureturing-lean-emission -- trureturing-lean-report verify' in trace, 'alpha.7 verifier route absent')
        if not good:
            require(diagnostics[case] in (out + err).lower(), case + ': verifier rejection reason differs')
        marker = directory / (case + '.child.json')
        child = ('import hashlib,json,os,pathlib,sys; '
                 'p=pathlib.Path(os.environ["STRATALINT_LEAN_REPORT"]); '
                 'pathlib.Path(sys.argv[1]).write_text(json.dumps({"path":str(p),"sha256":hashlib.sha256(p.read_bytes()).hexdigest()}))')
        result, out, err = command(directory, case + '-consumer', [CONSUMER, '--role', 'scribe-consumer',
                   '--report', artifact, '--targets', targets, '--', 'python3', '-c', child, marker],
                   expected=(0,) if good else (1, 2), required=False)
        require(result['matched'] and marker.is_file() == good, case + ': report-consumer failed child admission contract')
        if not good:
            require(diagnostics[case] in (out + err).lower(), case + ': consumer rejection reason differs')
        if good:
            snapshot = json.loads(marker.read_bytes())
            require(snapshot['sha256'] == sha(artifact) and snapshot['path'] != str(artifact) and not Path(snapshot['path']).exists(),
                    'consumer snapshot was not a verified independent copy with cleanup')
    if current is not None:
        # A document-only affected manifest independently selects these truth anchors
        # and all projection fixture roots. Both completed reports retain their own
        # provenance; no fabricated aggregate or relaxed scope is supplied.
        owner = 'D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena'
        root_document = 'Blueprint/' + owner.replace('.', '/') + '.scribe.cs'
        root_manifest = directory / 'root-document.nul'
        require(root_document in read_paths(DOCS) and owner in roots, 'representative document absent')
        write_paths(root_manifest, [root_document])
        document_plan = directory / 'document-current-plan.json'
        command(directory, 'document-current-plan', ['python3', PLANNER, root_manifest, '--base', BASE, '--write-plan', document_plan])
        requested_roots = set(json.loads(document_plan.read_bytes())['targets'])
        require(requested_roots == set(expected_projection_roots()) | {owner}, 'representative plan differs from the original 19-root current probe')
        # The real seven-document Make emission already prepared the root and its
        # imports. Obtain a separate production report with the original one-root
        # request, preserving its sidecars before combining manifest entries.
        root_report = directory / 'root-document/scoped-lean-report.json'
        root_report.parent.mkdir()
        command(directory, 'root-report', ['make', 'lean-report-scoped', 'LEAN_TARGETS=' + owner,
                                            'LEAN_REPORT=' + str(root_report)])
        detail = report_details(root_report)
        require(detail['roots'] == [owner], 'one-root report has incorrect provenance')
        save(directory / 'root-report.json', detail)
        manifests = [*current['report_paths'], root_report]
        actual_roots = {root for item in manifests for root in report_details(item)['roots']}
        require(actual_roots == requested_roots, 'document current has incomplete or excess actual report roots')
        complete = directory / 'document-current-reports.nul'
        write_paths(complete, manifests)
        document_args = ['dotnet', CLI, 'check-current', '--changed-paths-from', root_manifest, '--scoped-reports-from']
        command(directory, 'document-current', [*document_args, complete])
        partial = directory / 'document-current-partial.nul'
        write_paths(partial, [root_report])
        result, out, err = command(directory, 'document-current-partial', [*document_args, partial], expected=(2,), required=False)
        require(result['matched'] and b'scoped Lean report is missing roots:' in out + err,
                'full document current accepted the historical partial coverage or failed for another reason')
        wrong = directory / 'unexpected-current.nul'
        write_paths(wrong, [report])
        result, out, err = command(directory, 'current-unexpected-roots', [*current['current_args'], wrong, *current['current_tail']], expected=(2,), required=False)
        require(result['matched'] and b'unexpected roots in scoped Lean report' in out + err, 'full current failed wrong-root rejection contract')
    # Real Scribe emission under malformed transport must never be entered.
    before = {path: sha(ROOT / (path.removesuffix('.scribe.cs') + '.md')) for path in read_paths(DOCS)}
    result, _, _ = command(directory, 'corrupt-scribe', [CONSUMER, '--role', 'scribe-consumer', '--report', bad,
               '--targets', requested, '--', 'dotnet', SCRIBE, 'emit', '--paths-from', DOCS, '--scoped'], expected=(1, 2), required=False)
    after = {path: sha(ROOT / (path.removesuffix('.scribe.cs') + '.md')) for path in read_paths(DOCS)}
    require(result['matched'] and before == after, 'corrupt emission changed Markdown or accepted the bad report')


def stage(mode, directory):
    directory.mkdir(exist_ok=True)
    result = {'mode': mode, 'errors': []}
    save(directory / 'pin.json', json.loads(PIN.read_bytes()))
    save(directory / 'verifier-state.json', dict(present=VERIFIER.is_file(), sha256=sha(VERIFIER) if VERIFIER.is_file() else None,
                                                 entry_sha256=sha(ROOT / SCRIPT)))
    if mode == 'candidate':
        _, path, _ = command(directory, 'independent-verifier', ['mise', 'exec', 'http:trureturing-lean-emission', '--', 'which', 'trureturing-lean-report'])
        binary = Path(path.decode().strip())
        save(directory / 'independent-verifier.json', dict(path=str(binary), sha256=sha(binary)))
    current = None
    try:
        scope, paths = production_plan(directory)
        current = validate_current(directory, scope, paths)
        result['current_exit'] = current['actual_exit']
        result['delta_exit'] = current['delta_exit']
        if not current['success']:
            result['errors'].append('real Make test or protected delta returned a failing exit')
    except Exception as exc:
        result['errors'].append('current: ' + str(exc))
        traceback.print_exc()
    try:
        roots = document_roots(directory)
        report, emit_ok = emit(directory)
        if not emit_ok:
            result['errors'].append('real Make emission failed, emitted incomplete file set, or changed committed Markdown')
        shell_cases(directory, report, roots, mode, current)
    except Exception as exc:
        result['errors'].append('emission: ' + str(exc))
        traceback.print_exc()
    save(directory / 'outcome.json', result)
    return result


def compare():
    modes = ('original', 'candidate', 'rollback')
    comparison = {}
    for name in ('current-reports.json', 'emission-report.json', 'root-report.json', 'markdown.json'):
        paths = [AREA / mode / name for mode in modes]
        if not all(path.is_file() for path in paths):
            comparison[name] = {'present': False, 'equal': False}
            continue
        data = [json.loads(path.read_bytes()) for path in paths]
        if name == 'markdown.json':
            values = [item['generated'] for item in data]
            bytes_equal = all((AREA / mode / 'markdown' / path).read_bytes() == (AREA / 'original/markdown' / path).read_bytes()
                              for mode in modes[1:] for path in values[0] if path in values[modes.index(mode)])
            comparison[name] = {'present': True, 'equal': values[0] == values[1] == values[2] and bytes_equal,
                                'all_committed_equal': all(item['committed_bytes_equal'] for item in data), 'files': values}
            continue
        groups = [items if isinstance(items, list) else [items] for items in data]
        # Record strict bundle equality, plus semantic equality with the full input and
        # per-module provenance retained. ZIP byte equality can depend on metadata.
        semantics = [[dict(roots=item['roots'], modules=item['modules'], inputs=item['inputs'], report_sha256=item['bundle_sha256']['report'],
                           module_reports={module: origin['report_sha256'] for module, origin in item['module_origins'].items()})
                      for item in group] for group in groups]
        hashes = [[item['bundle_sha256'] for item in group] for group in groups]
        comparison[name] = {'present': True, 'equal': semantics[0] == semantics[1] == semantics[2],
                            'bundle_bytes_equal': hashes[0] == hashes[1] == hashes[2], 'bundle_sha256': hashes,
                            'origins_equal': all([item['module_origins'] for item in group] == [item['module_origins'] for item in groups[0]] for group in groups)}
    save(AREA / 'comparison.json', comparison)
    return all(item['equal'] for item in comparison.values())


def exercise():
    require(not os.environ.get('STRATALINT_REPORT_FACT_SELECTION'), 'replay requires fresh real scoped producer output')
    require(not os.environ.get('STRATALINT_SCOPED_REPORT_DRIVER'), 'use the published verifier/producer default driver')
    observer = AREA / 'bin/dotnet'
    observer.parent.mkdir()
    shutil.copyfile(FIXTURE / 'observe-dotnet.py', observer)
    observer.chmod(0o755)
    original_pin = json.loads((AREA / 'original-pin.json').read_bytes())
    candidate_pin = json.loads((AREA / 'candidate-pin.json').read_bytes())
    verifier = VERIFIER.read_bytes()
    outcomes = []
    try:
        # Explicit pinned external Make emitter, using its real emit-selected implementation.
        command(AREA, 'install-scribe', ['mise', '-C', 'Meta/scribe-emit', 'install', 'http:trureturing-scribe'])
        outcomes.append(stage('original', AREA / 'original'))
        PIN.write_bytes((AREA / 'candidate-pin.json').read_bytes())
        command(AREA, 'install-candidate', ['make', 'install-tools'])
        old, new = archive_members(original_pin), archive_members(candidate_pin)
        differences = {path: {'old': old.get(path), 'new': new.get(path)} for path in sorted(old.keys() | new.keys()) if old.get(path) != new.get(path)}
        save(AREA / 'archive-diff.json', differences)
        original_script = archive_script(original_pin)
        require(NEW_ROUTE not in original_script and original_script.count(OLD_ROUTE) == 1, 'old public archive lacks expected bundled route')
        expected = original_script.replace(OLD_ROUTE, NEW_ROUTE + OLD_ROUTE)
        require(archive_script(candidate_pin) == expected, 'public verifier entry differs from the intended four-line addition')
        build_judge(AREA / 'candidate')
        outcomes.append(stage('candidate', AREA / 'candidate'))
        before = PIN.read_bytes(), sha(ROOT / SCRIPT), sha(ROOT / CLI), sha(ROOT / SCRIBE), sha(PRODUCER)
        VERIFIER.unlink()
        outcomes.append(stage('rollback', AREA / 'rollback'))
        require(before == (PIN.read_bytes(), sha(ROOT / SCRIPT), sha(ROOT / CLI), sha(ROOT / SCRIBE), sha(PRODUCER)), 'rollback changed more than verifier selection')
        parity = compare()
        save(AREA / 'result.json', dict(outcomes=outcomes, comparisons_passed=parity,
                                        success=parity and all(not row['errors'] for row in outcomes)))
        require(parity and len(outcomes) == 3 and all(not row['errors'] for row in outcomes), 'emission comparison failed; inspect evidence')
        print('EMISSION_COMPARISON_OK', flush=True)
    finally:
        VERIFIER.write_bytes(verifier)
        # The worktree is disposable; retain candidate archive and build for diagnostics.
        PIN.write_bytes((AREA / 'original-pin.json').read_bytes())
        if not (AREA / 'result.json').exists():
            save(AREA / 'result.json', dict(outcomes=outcomes, success=False, completed=False))


if __name__ == '__main__':
    require(len(sys.argv) == 2 and sys.argv[1] in ('setup', 'plan', 'exercise'), 'usage: replay.py setup|plan|exercise')
    {'setup': setup, 'plan': plan, 'exercise': exercise}[sys.argv[1]]()
