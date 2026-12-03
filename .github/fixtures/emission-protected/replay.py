#!/usr/bin/env python3
"""Replay the real fixed host entry points with independently released tools."""
import base64
import gzip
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
import tomllib
import zipfile

HOST = '134736939e4725bc419512c5b006617282e919c0'
BASE = '27d1c082d8a232aa164ab525744bab6141f3518d'
INSTALLATION = 'd6793122abdd7590ff1a3502f7cd2207258cd65b'
ALPHA_SOURCE = '30c3f4cc5f2c272e24059737f4171279b3c25194'
REPAIR_HOST = 'fe30c24498e66481cc98a3e3ee3215f9d67d49f9'
REPAIR_SOURCE = '27f9ab70a2cdf16ae602508ff1fbc346399ccc7c'
CANDIDATE_PIN = {
    'version': 'v0.1.1-pr.133.297.g3d4cb619f253',
    'source_sha': '3d4cb619f253208061b7dcf81108afc060cde82e',
    'sha256': '55dd2c29edfe0bc8a7cdb8bc6dcfed8d33cd3162e89d00d834b359e07af77024',
    'previous_pin': '9ac0d64eea2694e64a429862d0b391ad792b48da',
}
FACT_ENV = 'STRATALINT_REPORT_FACT_SELECTION'
FACT_SCHEMA = 'stratalint-scoped-lean-report-facts-v1'
RAW_SCHEMA = 'stratalint-raw-lean-report-v4'
RAW = 'raw-lean-report.json'
PROTECTED_ROOT = 'D5.S0.Computability.BinaryMachine.TapeEquiv'

ROOT = Path.cwd().resolve()
FIXTURE = Path(__file__).resolve().parent
AREA = Path(os.environ['RUNNER_TEMP']) / 'emission-comparison'
SHARED_SELECTION = AREA / 'shared-report-facts.json'
PROTECTED_SELECTION = AREA / 'protected-report-facts.json'
PIN = ROOT / 'Meta/tools-release.json'
VERIFIER = ROOT / '.config/mise/conf.d/lean-emission-verifier.toml'
CLI = 'tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll'
SCRIBE = 'tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
ADMISSION_PROBE = AREA / 'admission-probe/bin/Release/net10.0/AdmissionProbe.dll'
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


def command(directory, name, argv, *, expected=(0,), env=None, required=True, timeout=None):
    directory.mkdir(parents=True, exist_ok=True)
    args = list(map(str, argv))
    stdout = directory / (name + '.stdout.log')
    stderr = directory / (name + '.stderr.log')
    with stdout.open('wb') as out, stderr.open('wb') as err:
        status = subprocess.run(args, cwd=ROOT, env=env or ENV, stdout=out, stderr=err, timeout=timeout).returncode
    result = dict(command=args, exit=status, expected=list(expected), matched=status in expected,
                  stdout=stdout.name, stderr=stderr.name)
    save(directory / (name + '.command.json'), result)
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
        files = {}
        for member in stream:
            if member.isdir():
                continue
            require(member.isfile() and member.name not in files, 'unexpected tools archive entry: ' + member.name)
            files[member.name] = {'sha256': digest_bytes(stream.extractfile(member).read()),
                                  'executable': bool(member.mode & 0o100)}
        require(files, 'empty tools archive')
        return files


def archive_script(pin):
    archive = ROOT / 'build/tools-releases' / (pin['sha256'] + '.tar.gz')
    with tarfile.open(archive, 'r:gz') as stream:
        return stream.extractfile(SCRIPT).read()


def install_reader():
    spec = importlib.util.spec_from_file_location('host_install_tools', ROOT / '.github/scripts/install-tools.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check_verifier_pin(data, source, version):
    """Authenticate the complete pin against the public release and exact tag."""
    require(data.startswith(f'# Source {source}\n'.encode()), 'verifier source comment differs')
    config = tomllib.loads(data.decode())
    tool, = config['tools']
    require(tool == 'http:trureturing-lean-emission', 'unexpected verifier tool')
    pin = config['tools'][tool]
    require(pin['version'] == version, 'unexpected released verifier version')
    require(pin['strip_components'] == 1 and pin['bin_path'] == 'tools/lean-inspector', 'unexpected verifier layout')
    tag = 'inspector-v' + version
    repository = 'the-omega-institute/trureturing-harness-lean'
    installer = install_reader()
    commit = installer.api(repository, f'commits/{tag}')
    require(commit['sha'] == source, 'public verifier tag/source mismatch')
    release = installer.api(repository, f'releases/tags/{tag}')
    require(release['tag_name'] == tag and not release['draft'], 'verifier release is not public')
    platforms = {'linux-arm64': 'linux-aarch64', 'linux-x64': 'linux-x86_64', 'macos-arm64': 'macos-aarch64'}
    require(set(pin['platforms']) == set(platforms), 'verifier pin must bind all release platforms')
    for platform, asset_platform in platforms.items():
        name = f'trureturing-lean-report-{asset_platform}.tar.gz'
        asset, = [row for row in release['assets'] if row['name'] == name]
        bound = pin['platforms'][platform]
        require(bound['url'] == f'https://github.com/{repository}/releases/download/{tag}/{name}'
                and re.fullmatch(r'sha256:[0-9a-f]{64}', bound['checksum'])
                and asset['digest'] == bound['checksum'] and asset['state'] == 'uploaded',
                'published verifier URL or digest mismatch: ' + platform)
    save(AREA / ('verifier-' + version + '.json'), dict(source=source, tag=tag, version=version, platforms=pin['platforms']))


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
    installer = install_reader()
    record = installer.api(installer.CONSUMER, f'contents/Meta/tools-release.json?ref={INSTALLATION}')
    require(record['type'] == 'file' and record['encoding'] == 'base64', 'invalid installation pin record')
    require(installer.parse_pin(base64.b64decode(record['content'])) == CANDIDATE_PIN,
            'fixed installation pin differs')
    require(CANDIDATE_PIN['previous_pin'] == old_blob, 'unexpected paired predecessor')
    # The historical release was already paired. Its exact published identity must
    # still verify even if the former PR head has advanced.
    installer.verify_adopted_source(CANDIDATE_PIN, inherited=True)
    require(installer.contains(original['source_sha'], CANDIDATE_PIN['source_sha']),
            'public tools source must include fixed original tools source')
    save(AREA / 'public-pair.json', dict(pin=CANDIDATE_PIN, host_installation=INSTALLATION,
                                        host_base=BASE, predecessor=original, predecessor_blob=old_blob))
    save(AREA / 'candidate-pin.json', CANDIDATE_PIN)
    check_verifier_pin(VERIFIER.read_bytes(), ALPHA_SOURCE, '0.1.0-alpha.7')
    repair_host = os.environ.get('REPAIR_HOST') or REPAIR_HOST
    require(repair_host == REPAIR_HOST, 'repair_host must be the published alpha.10 installation')
    tools_record = installer.api(installer.CONSUMER, f'contents/Meta/tools-release.json?ref={repair_host}')
    require(installer.parse_pin(base64.b64decode(tools_record['content'])) == CANDIDATE_PIN,
            'repair host must carry the fixed published tools installation')
    record = installer.api(installer.CONSUMER, f'contents/{VERIFIER.relative_to(ROOT)}?ref={repair_host}')
    require(record['type'] == 'file' and record['encoding'] == 'base64', 'invalid repair pin record')
    pin = base64.b64decode(record['content'])
    check_verifier_pin(pin, REPAIR_SOURCE, '0.1.0-alpha.10')
    (AREA / 'repair.toml').write_bytes(pin)
    save(AREA / 'repair-host.json', dict(host=repair_host, blob=record['sha'], source=REPAIR_SOURCE,
                                        pin_sha256=sha(AREA / 'repair.toml')))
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


def hosted_scope(directory, paths, native_scope, name='hosted-scope'):
    _, output, _ = command(directory, name, ['mise', '-C', 'Meta/ci-unit-definition', 'exec',
                           'http:trureturing-scribe-lean-inputs', '--', '/usr/bin/env', '-C', ROOT,
                           'trureturing-scribe', 'lean-inputs', '--affected', '--paths-from', paths, '--base', BASE])
    hosted = json.loads(output)
    save(directory / (name + '-plan.json'), hosted)
    require(set(hosted['targets']) == set(native_scope['targets'])
            and set(hosted['programs']) == set(native_scope['programs']),
            'separately registered hosted scanner differs from native plan')


def production_plan(directory):
    paths = directory / 'planned-paths.nul'
    plan = directory / 'plan.json'
    command(directory, 'paths', ['mise', '-C', 'Meta/local-ci-paths', 'exec', 'http:chrono-ci', '--',
                                 '/usr/bin/env', '-C', ROOT, 'chrono-ci', 'worktree-paths', BASE, paths])
    command(directory, 'lean-plan', ['python3', PLANNER, paths, '--base', BASE, '--write-plan', plan])
    scope = json.loads(plan.read_bytes())
    require(set(expected_projection_roots()) == set(scope['targets']), 'fixed projection roots differ from production plan')
    hosted_scope(directory, paths, scope)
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
    command(directory, 'write-report-selection', ['python3', PLANNER, paths, '--cache-targets',
            '--read-plan', directory / 'plan.json', '--report-selection', directory / 'report-selection.json'])
    selected = json.loads((directory / 'report-selection.json').read_bytes())
    require(selected['roots'] == scope['targets'] and set(selected['roots']) <= set(selected['members']),
            'cache reader report selection differs from actual admission roots')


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
    require((ROOT / args[0]).resolve() == (ROOT / CLI).resolve()
            and args[1:] == expected_args[1:], 'unexpected real check-current argv')
    reports = list(map(Path, read_paths(capture / 'reports.nul')))
    require(reports, 'real current used no scoped reports')
    require(all(json.loads(report.read_bytes())['schema'] == 'stratalint-scoped-lean-report-v2' for report in reports), 'fresh Make test unexpectedly used facts')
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
        require(json.loads(report.read_bytes())['schema'] == 'stratalint-scoped-lean-report-v2', 'fresh emission unexpectedly used facts')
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
        # the released mise route or the bundled Python fallback.
        result, out, err = command(directory, case + '-verify', ['bash', '-x', SCRIPT, 'verify-scoped',
                   '--repository', ROOT, '--report', artifact, '--targets', targets], expected=(0,) if good else (1, 2), required=False)
        trace = err.decode(errors='replace')
        expected_route = 'exec mise -C ' if mode == 'candidate' else 'exec python3 -B '
        require(result['matched'] and expected_route in trace, f'{case}: unexpected verifier result or route')
        if mode == 'candidate':
            require('http:trureturing-lean-emission -- trureturing-lean-report verify' in trace, 'released verifier route absent')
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
            require(snapshot['sha256'] == sha(artifact) and Path(snapshot['path']).resolve() != artifact.resolve()
                    and not Path(snapshot['path']).exists(),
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
        document_scope = json.loads(document_plan.read_bytes())
        hosted_scope(directory, root_manifest, document_scope, 'hosted-document-scope')
        requested_roots = set(document_scope['targets'])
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
        groups = [sorted(items, key=lambda item: item['roots']) if isinstance(items, list) else [items] for items in data]
        # Record strict bundle equality, plus semantic equality with the full input and
        # per-module provenance retained. ZIP byte equality can depend on metadata.
        semantics = [[dict(roots=item['roots'], modules=item['modules'], inputs=item['inputs'], report_sha256=item['bundle_sha256']['report'],
                           module_reports={module: origin['report_sha256'] for module, origin in item['module_origins'].items()})
                      for item in group] for group in groups]
        hashes = [[item['bundle_sha256'] for item in group] for group in groups]
        comparison[name] = {'present': True, 'equal': semantics[0] == semantics[1] == semantics[2],
                            'bundle_bytes_equal': hashes[0] == hashes[1] == hashes[2], 'bundle_sha256': hashes,
                            'origins_equal': all([item['module_origins'] for item in group] == [item['module_origins'] for item in groups[0]] for group in groups)}
    commands = ['corrupt-verify', 'unknown-root-verify', 'wrong-registered-root-verify', 'incomplete-verify',
                'corrupt-consumer', 'unknown-root-consumer', 'wrong-registered-root-consumer', 'incomplete-consumer',
                'current-corrupt', 'current-missing-roots', 'document-current-partial', 'current-unexpected-roots',
                'corrupt-scribe', 'protected-delta']
    statuses = {}
    for name in commands:
        paths = [AREA / mode / (name + '.command.json') for mode in modes]
        exits = [json.loads(path.read_bytes())['exit'] if path.is_file() else None for path in paths]
        statuses[name] = dict(exits=exits, equal=None not in exits and len(set(exits)) == 1)
    comparison['exact-exits'] = dict(equal=all(row['equal'] for row in statuses.values()), commands=statuses)
    save(AREA / 'comparison.json', comparison)
    return all(item['equal'] for item in comparison.values())


def canonical(value):
    text = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(', ', ': '), allow_nan=False)
    def escape(match):
        offset = ord(match[0]) - 0x10000
        return f'\\u{0xD800 + (offset >> 10):04X}\\u{0xDC00 + (offset & 1023):04X}'
    return (re.sub(r'[\U00010000-\U0010ffff]', escape, text) + '\n').encode()


def digest_bytes(data):
    return hashlib.sha256(data).hexdigest()


def singleton_digest(row):
    return digest_bytes(canonical({'schema': RAW_SCHEMA, 'modules': [row]}))


def material_address(data):
    return 'sha256/' + digest_bytes(b'trureturing:statement:v1\0' + data)


def restored():
    receipt = json.loads(SHARED_SELECTION.read_bytes())
    outcome = json.loads((AREA / 'shared-restore.json').read_bytes())
    stats = outcome['stats']
    require(receipt['schema'] == 'lean-report-fact-selection-v1'
            and stats['fact_hits'] == len(receipt['keys'])
            and bool(receipt['keys']) == bool(receipt['rows']), 'inconsistent shared-cache restore receipt')
    requested = json.loads((AREA / 'cache-plan/report-selection.json').read_bytes())
    require(stats['report_roots'] == len(requested['roots'])
            and set(receipt['keys']) <= set(requested['members']), 'wrong shared-cache request')
    save(AREA / 'shared-cache-evidence.json', dict(**outcome, hit=bool(receipt['keys']),
                                                 selection_sha256=sha(SHARED_SELECTION)))


def isolated_restore():
    """Exercise the production writers and PR reader against private fixture storage."""
    import tempfile

    sys.path[:0] = [str(ROOT / '.github/scripts'), str(ROOT / 'tools/scripts/worktree')]
    from lean_artifact_inventory import PROJECT_BUILD
    from lean_cache import publication_mathlib
    from lean_module_cache import checkout_targets, shard_fingerprint
    from lean_module_dag import unit_key
    from lean_module_shards import pack_shard, report_fact_path, report_paths
    from report_progress_units import compose_unit_facts, producer_fact_graph, publish_catalog, save_units, select_units

    directory = AREA / 'isolated-cache'
    report = directory / 'fresh/scoped-lean-report.json'
    targets = 'LEAN_TARGETS=' + PROTECTED_ROOT
    command(directory, 'prepare', ['make', 'lean-report-prepare', targets], timeout=600)
    command(directory, 'fresh', ['make', 'lean-report-scoped', targets, 'LEAN_REPORT=' + str(report)], timeout=300)
    raw = {row['module'] for row in json.loads(report.read_bytes())['modules']}
    require(report_details(report)['roots'] == [PROTECTED_ROOT] and 1 < len(raw) <= 4,
            'unexpected scope for the bounded fact exercise')
    modules, target_rows = checkout_targets(ROOT, kind='report', requested=sorted(raw))
    fact_graph = producer_fact_graph(ROOT, target_rows)
    mathlib, _ = publication_mathlib(ROOT)
    compiler_members = [PROTECTED_ROOT]
    compiler_input = target_rows[PROTECTED_ROOT]['compiler_input']
    compiler_targets = {PROTECTED_ROOT: {'key': compiler_input}}
    compiler_fingerprint = shard_fingerprint(mathlib, compiler_targets, compiler_members, 'compiler')
    compiler_id = unit_key(mathlib, {PROTECTED_ROOT: compiler_input})
    planned = {compiler_id: dict(members=compiler_members)}
    source = git('rev-parse', 'HEAD').decode().strip()
    require(source == HOST and ENV['STRATALINT_CACHE_WRITES'] == 'false', 'wrong isolated producer checkout')

    bridge = FIXTURE / 'restore.mjs'
    with tempfile.TemporaryDirectory(prefix='emission-fact-transport-') as temporary:
        storage = Path(temporary).resolve()
        compiler = pack_shard(ROOT, modules, compiler_members, storage / 'compiler.tar.gz',
                              compiler_fingerprint, kind='compiler', verify_compilers=True)
        receipts = {compiler_id: compiler}
        units = select_units(dict(mathlib=mathlib, compiler_dag=dict(units=planned)), target_rows, receipts,
                             fact_keys=fact_graph[0])
        prepared = compose_unit_facts(ROOT, units, fact_graph, raw)
        require(prepared == raw and set(units[compiler_id]['facts']) == {PROTECTED_ROOT},
                'production fact composer did not cover the bounded scope')
        env = dict(ENV, EMISSION_FIXTURE_CACHE=str(storage), LEAN_REPORT_CACHE_BRIDGE=str(bridge),
                   LEAN_MODULE_ACTIONS_CACHE='0', **{FACT_ENV: str(PROTECTED_SELECTION)})
        env.pop('GITHUB_OUTPUT', None)
        # The writer spawns the same bridge as the reader. Both use the private transport.
        transport_env = {'EMISSION_FIXTURE_CACHE': str(storage), 'STRATALINT_CACHE_WRITES': 'false'}
        previous_env = {key: os.environ.get(key) for key in transport_env}
        os.environ.update(transport_env)
        try:
            confirmed = save_units(ROOT, bridge, source, modules, units, raw, prepared_facts=prepared)
            require(confirmed == units.keys(), 'verified unit writer did not confirm the unit')
            require(publish_catalog(ROOT, bridge, source, mathlib, units, target_rows,
                                    present={row['id'] for row in units.values()}, fact_keys=fact_graph[0],
                                    planned=planned, state={'catalog': None}), 'fixture catalog was not stored')
        finally:
            for key, value in previous_env.items():
                if value is None:
                    del os.environ[key]
                else:
                    os.environ[key] = value
        save(directory / 'units.json', dict(source=source, compiler=compiler, units=units))
        build = ROOT / PROJECT_BUILD
        for name in raw:
            for relative in (*report_paths(name), report_fact_path(name)):
                (build / relative).unlink(missing_ok=True)
            (build / 'lean-inspector/report-candidates' / (name + '.zip')).unlink(missing_ok=True)
        request = directory / 'request.json'
        save(request, dict(roots=[PROTECTED_ROOT], members=sorted(raw)))
        PROTECTED_SELECTION.unlink(missing_ok=True)
        _, out, _ = command(directory, 'restore', [sys.executable, '-B',
                            ROOT / '.github/scripts/restore_report_progress.py', '--report-selection',
                            request, '--actions-only'], env=env, timeout=180)
        stats = json.loads(out.splitlines()[-1])
        require(stats['fact_hits'] == 1 and stats['fact_covered'] == len(raw)
                and stats['already_present'] == 0 and stats['restored_module_names'] == [PROTECTED_ROOT],
                'production reader did not restore the isolated fact and material owner')
        save(directory / 'restore-stats.json', stats)
    verify_protected_restore()


def verify_protected_restore():
    import io

    path = PROTECTED_SELECTION
    selection = json.loads(path.read_bytes())
    requested = json.loads((AREA / 'isolated-cache/request.json').read_bytes())
    require(selection['schema'] == 'lean-report-fact-selection-v1' and selection['keys'] and selection['rows'],
            'protected cache missed: no authenticated fact selection')
    require(set(selection['keys']) <= set(requested['members']), 'unexpected protected fact frontier')
    inspector = ROOT / '.lake/build/lean-inspector'
    observed = {}
    root_rows = {}
    for name, key in selection['keys'].items():
        fact_path = inspector / 'report-facts' / (name + '.json.gz')
        with gzip.open(fact_path, 'rt', encoding='utf-8') as stream:
            fact = json.load(stream)
        require((fact['schema'], fact['module'], fact['input']) == ('lean-report-root-facts-v1', name, key),
                'restored fact does not match selected input')
        if name in requested['roots']:
            compact = fact['facts'][name]
            fields = ('name', 'name_key', 'kind', 'include_in_statement', 'axioms', 'statement_id', 'type_sha256')
            declarations = []
            for values in compact['declarations']:
                declaration = dict(zip(fields, values, strict=True))
                declaration['axioms'] = compact['axioms'][declaration['axioms']]
                declarations.append(declaration)
            root_rows[name] = dict(compact['header'], declarations=declarations)
        for module, compact in fact['facts'].items():
            origin = compact['origin']
            require(selection['rows'].get(module) == origin['report_sha256'], 'restored row digest differs from reader selection')
            row_evidence = dict(frontier=name, input_key=key, fact_sha256=sha(fact_path),
                                row_sha256=origin['report_sha256'], origin=origin)
            if module == name or module not in observed:
                observed[module] = row_evidence
    require(set(observed) == set(selection['rows']), 'selection contains a row absent from restored facts')
    # A root's named material must actually come from a previously restored module ZIP.
    # Record the chosen material and its singleton report hash before any Lean execution.
    witnesses = []
    for name in sorted(set(requested['roots']) & selection['keys'].keys()):
        for family in ('modules', 'report-candidates'):
            archive = inspector / family / (name + '.zip')
            if not archive.is_file():
                continue
            with zipfile.ZipFile(archive) as outer:
                raw = outer.read(RAW)
                if digest_bytes(raw) != observed[name]['row_sha256']:
                    continue
                require(json.loads(outer.read(RAW + '.provenance.json')) == observed[name]['origin'],
                        'restored origin differs from the original archive')
                row, = json.loads(raw)['modules']
                require(row == root_rows[name], 'restored compact root fact differs from the actual module row')
                require(observed[name]['frontier'] == name and row['module'] == name and singleton_digest(row) == observed[name]['row_sha256'],
                        'restored singleton differs from selected row')
                if not row['declarations']:
                    continue
                address = 'sha256/' + row['declarations'][0]['type_sha256'].removeprefix('sha256:')
                with zipfile.ZipFile(io.BytesIO(outer.read(RAW + '.materials.zip'))) as materials:
                    data = materials.read(address)
                require(material_address(data) == address, 'restored source material address invalid')
                witnesses.append(dict(module=name, archive=str(archive), archive_sha256=sha(archive),
                                      address=address, material_sha256=digest_bytes(data), **observed[name]))
                break
    require(witnesses, 'restore had no selected root with an actual restored required material')
    save(AREA / 'restored-evidence.json', dict(selection_sha256=sha(path), keys=selection['keys'],
                                              rows=observed, material_witnesses=witnesses))


def produce_protected():
    directory = AREA / 'protected-input'
    directory.mkdir()
    path = PROTECTED_SELECTION
    evidence = json.loads((AREA / 'restored-evidence.json').read_bytes())
    require(sha(path) == evidence['selection_sha256'],
            'fact selection differs from authenticated restore')
    roots = [PROTECTED_ROOT]
    targets = 'LEAN_TARGETS=' + ' '.join(roots)
    report = directory / 'scoped-lean-report.json'
    env = dict(ENV, STRATALINT_LEAN_REPORT_LOG_DIR=str(report) + '.logs', **{FACT_ENV: str(path)})
    _, out, err = command(directory, 'produce', ['make', 'lean-report-scoped', targets,
                            'LEAN_REPORT=' + str(report)], env=env, timeout=300)
    provenance = json.loads(Path(str(report) + '.provenance.json').read_bytes())
    value = json.loads(report.read_bytes())
    require(value['schema'] == FACT_SCHEMA and provenance.get('protected_facts') is True,
            'producer did not emit protected facts')
    require(provenance['inputs']['scope']['roots'] == roots, 'wrong protected report roots')
    require(re.search(rb'Protected Report facts: [1-9][0-9]* selected hits cover [1-9][0-9]* modules', out + err),
            'producer did not report a real fact hit')
    rows = {row['module']: row for row in value['modules']}
    work = json.loads((Path(str(report) + '.logs') / 'work.json').read_bytes())
    extracted = set(work['extracted_module_names'])
    selection = json.loads(path.read_bytes())
    with zipfile.ZipFile(str(report) + '.materials.zip') as materials:
        available = set(materials.namelist())
        witnessed = []
        for witness in evidence['material_witnesses']:
            name, address = witness['module'], witness['address']
            if name in rows and address in available:
                require(name not in extracted and sha(Path(witness['archive'])) == witness['archive_sha256'],
                        'required root material was regenerated instead of using the restored hit')
                require(singleton_digest(rows[name]) == witness['row_sha256']
                        and provenance['module_origins'][name] == witness['origin'],
                        'actual protected report row differs from restored singleton')
                require(digest_bytes(materials.read(address)) == witness['material_sha256'],
                        'required material differs from restored source material')
                witnessed.append(witness)
        require(witnessed, 'no restored selected row and required material in actual report')
        # The omitted inherited material makes deletion of a single trusted row
        # observationally meaningful. This cannot be a fully materialized fresh report.
        omitted = [
            (name, address) for name, row in rows.items() if name in selection['rows'] and name not in roots
            for address in sorted({'sha256/' + d['type_sha256'][7:] for d in row['declarations']} - available)
        ]
    require(omitted, 'protected report contains no selected inherited row with omitted material')
    witness = witnessed[0]
    inherited, absent_address = omitted[0]
    save(directory / 'hit.json', dict(witness=witness, omitted_row=inherited, omitted_material=absent_address,
                                     work=work, report=report_details(report)))
    make_mutations(directory, report, path, witness, inherited)
    return report


def build_admission_probe():
    project = AREA / 'admission-probe/AdmissionProbe.csproj'
    project.parent.mkdir()
    shutil.copyfile(FIXTURE / 'admission-probe.cs', project.parent / 'Program.cs')
    project.write_text(
        '<Project Sdk="Microsoft.NET.Sdk"><PropertyGroup><OutputType>Exe</OutputType>'
        '<TargetFramework>net10.0</TargetFramework><ImplicitUsings>enable</ImplicitUsings>'
        '<Nullable>enable</Nullable></PropertyGroup></Project>\n')
    command(project.parent, 'build', ['dotnet', 'build', project, '-c', 'Release', '--nologo'])


def make_mutations(directory, report, selected, witness, inherited):
    selection = json.loads(selected.read_bytes())
    rows_only = dict(schema=selection['schema'], rows=dict(selection['rows']))
    save(directory / 'rows-only-selection.json', rows_only)
    rows_only['rows'][inherited] = '0' * 64 if rows_only['rows'][inherited] != '0' * 64 else '1' * 64
    save(directory / 'rows-only-wrong-digest.json', rows_only)
    incorrect = json.loads(selected.read_bytes())
    name = witness['module']
    incorrect['rows'][name] = '0' * 64 if selection['rows'][name] != '0' * 64 else '1' * 64
    save(directory / 'wrong-selection.json', incorrect)
    del selection['rows'][inherited]
    save(directory / 'missing-row-selection.json', selection)
    mutated = copy_bundle(report, directory / 'wrong-origin' / report.name)
    origin_path = Path(str(mutated) + '.provenance.json')
    provenance = json.loads(origin_path.read_bytes())
    old_digest = provenance['module_origins'][name]['report_sha256']
    provenance['module_origins'][name]['report_sha256'] = '0' * 64 if old_digest != '0' * 64 else '1' * 64
    origin_path.write_bytes(canonical(provenance))
    mutated = copy_bundle(report, directory / 'missing-material' / report.name)
    archive = Path(str(mutated) + '.materials.zip')
    archive.unlink()
    with zipfile.ZipFile(str(report) + '.materials.zip') as source, zipfile.ZipFile(archive, 'w') as target:
        require(witness['address'] in source.namelist(), 'required material mutation is ineffective')
        for info in source.infolist():
            if info.filename != witness['address']:
                target.writestr(info, source.read(info))


def observed_case(directory, name, argv, selection, *, success, diagnostic=None, dispatch=None, external=False):
    calls = directory / (name + '.calls')
    trace = directory / (name + '.trace')
    env = dict(ENV, BASH_ENV=str(FIXTURE / 'observe-verifier.sh'),
               EMISSION_VERIFY_CALLS=str(calls), EMISSION_VERIFY_TRACE=str(trace))
    env.pop(FACT_ENV, None)
    if selection is not None:
        env[FACT_ENV] = str(selection)
    csharp = argv[0] == 'dotnet'
    expected = (0,) if success else (2,) if csharp else (1,)
    result, out, err = command(directory, name, argv, env=env, expected=expected, required=False)
    entered = calls.is_file()
    log = trace.read_text() if trace.is_file() else err.decode(errors='replace')
    if entered:
        require(calls.read_text().splitlines()[0] == 'verify-scoped', name + ': unexpected invocation')
        route = 'exec mise -C ' if external else 'exec python3 -B '
        require(route in log, name + ': verifier route differs')
        if external:
            require('http:trureturing-lean-emission -- trureturing-lean-report verify' in log, name + ': released verifier route absent')
    if dispatch is not None:
        require(entered == dispatch, name + ': verifier entry stage differs')
    require(result['matched'], name + ': acceptance or rejection differs')
    if diagnostic:
        require(any(token in (out + err).lower() for token in diagnostic),
                name + ': unexpected rejection diagnostic')
    return dict(exit=result['exit'], verifier_entered=entered)


def protected_cases(mode, report, *, control=False):
    directory = AREA / 'protected' / mode
    directory.mkdir(parents=True)
    inputs = report.parent
    requested = PROTECTED_ROOT
    selection = PROTECTED_SELECTION
    protected_sha = report_details(report)['bundle_sha256']
    save(directory / 'mode.json', dict(pin=json.loads(PIN.read_bytes()), verifier_pin_sha256=sha(VERIFIER) if VERIFIER.is_file() else None,
                                      entry_sha256=sha(ROOT / SCRIPT), assemblies={str(p): sha(ROOT / p) for p in (CLI, SCRIBE, PRODUCER)}))
    if mode in ('alpha.7', 'candidate'):
        _, binary_path, _ = command(directory, 'verifier-executable', ['mise', 'exec', 'http:trureturing-lean-emission',
                                                                      '--', 'which', 'trureturing-lean-report'])
        binary = Path(binary_path.decode().strip())
        save(directory / 'verifier-executable.json', dict(path=str(binary), sha256=sha(binary)))
    external = mode in ('alpha.7', 'candidate')
    row_or_material = b'protected row or required material mismatch'
    digest_failure = (b'differs from protected module', row_or_material)
    inherited_material_failure = (b'duplicate, missing, or unreferenced material',
                                  b'lean statement material archive is missing', row_or_material)
    root_material_failure = (b'missing required scoped material',
                             b'lean statement material archive is missing', row_or_material)
    cases = [
        ('valid', report, selection, True, None),
        ('rows-only', report, inputs / 'rows-only-selection.json', True, None),
        ('no-selection', report, None, False, (*inherited_material_failure, b'lean report schema',
                                               b'requires its cache restore selection')),
        ('wrong-selection', report, inputs / 'wrong-selection.json', False, digest_failure),
        ('rows-only-wrong-digest', report, inputs / 'rows-only-wrong-digest.json', False, digest_failure),
        ('missing-row-selection', report, inputs / 'missing-row-selection.json', False, inherited_material_failure),
        ('missing-material', inputs / 'missing-material' / report.name, selection, False, root_material_failure),
        ('wrong-origin', inputs / 'wrong-origin' / report.name, selection, False, (b'module production origin',)),
    ]
    if control:
        cases = cases[:1]
    results = {}
    for name, artifact, selected, good, diagnostic in cases:
        good = good and not control
        if control:
            diagnostic = (b'scoped provenance has unexpected fields',)
        rows = {}
        rows['verify'] = observed_case(directory, name + '-verify', ['bash', SCRIPT, 'verify-scoped',
                            '--repository', ROOT, '--report', artifact, '--targets', requested],
                            selected, success=good, diagnostic=diagnostic, dispatch=True, external=external)
        marker = directory / (name + '.child.json')
        child = ('import hashlib,json,os,pathlib,sys; '
                 'p=pathlib.Path(os.environ["STRATALINT_LEAN_REPORT"]); '
                 'pathlib.Path(sys.argv[1]).write_text(json.dumps({"path":str(p),"sha256":hashlib.sha256(p.read_bytes()).hexdigest()}))')
        rows['consumer'] = observed_case(directory, name + '-consumer', [CONSUMER, '--role', 'scribe-consumer',
                            '--report', artifact, '--targets', requested, '--', 'python3', '-c', child, marker],
                            selected, success=good, diagnostic=diagnostic, dispatch=True, external=external)
        require(marker.is_file() == good, name + ': unexpected child dispatch')
        if good:
            snapshot = json.loads(marker.read_bytes())
            require(snapshot['sha256'] == sha(artifact) and Path(snapshot['path']).resolve() != artifact.resolve()
                    and not Path(snapshot['path']).exists(), 'child did not receive a cleaned verified snapshot')
        rows['consumer']['child_entered'] = marker.is_file()
        manifest = directory / (name + '.reports.nul')
        write_paths(manifest, [artifact])
        args = ['dotnet', ADMISSION_PROBE, ROOT / CLI, ROOT, manifest, requested]
        rows['admission'] = observed_case(directory, name + '-admission', args, selected, success=good,
                                         diagnostic=diagnostic, dispatch=good or control or name == 'wrong-origin',
                                         external=external)
        results[name] = rows
        save(directory / 'cases.json', results)
    require(report_details(report)['bundle_sha256'] == protected_sha, 'consumer modified shared protected bundle')
    return results


def compare_protected(results):
    original = results['original']
    rollback = results['rollback']
    control = results['alpha.7']['valid']
    control_failed = (all(row['exit'] != 0 and row['verifier_entered'] for row in control.values())
                      and not control['consumer']['child_entered'])
    parity = original == rollback == results['candidate']
    save(AREA / 'protected-comparison.json', dict(exact_parity=parity, alpha7_control_failed=control_failed,
                                                 modes=results))
    return parity and control_failed



def exercise():
    require(not os.environ.get(FACT_ENV), 'fresh comparison requires an unset fact selection')
    require(not os.environ.get('STRATALINT_SCOPED_REPORT_DRIVER'), 'use the published verifier/producer default driver')
    observer = AREA / 'bin/dotnet'
    observer.parent.mkdir()
    shutil.copyfile(FIXTURE / 'observe-dotnet.py', observer)
    observer.chmod(0o755)
    original_pin = json.loads((AREA / 'original-pin.json').read_bytes())
    candidate_pin = json.loads((AREA / 'candidate-pin.json').read_bytes())
    shared_cache = json.loads((AREA / 'shared-cache-evidence.json').read_bytes())
    verifier = VERIFIER.read_bytes()
    outcomes = []
    protected = {}
    protected_errors = {}
    def check_protected(mode, report, *, control=False):
        try:
            protected[mode] = protected_cases(mode, report, control=control)
        except Exception as error:
            protected_errors[mode] = str(error)
            traceback.print_exc()
    try:
        # Explicit pinned external Make emitter, using its real emit-selected implementation.
        command(AREA, 'install-scribe', ['mise', '-C', 'Meta/scribe-emit', 'install', 'http:trureturing-scribe'])
        build_admission_probe()
        isolated_restore()
        protected_report = produce_protected()
        check_protected('original', protected_report)
        outcomes.append(stage('original', AREA / 'original'))
        PIN.write_bytes((AREA / 'candidate-pin.json').read_bytes())
        command(AREA, 'install-candidate', ['make', 'install-tools'])
        old, new = archive_members(original_pin), archive_members(candidate_pin)
        differences = {path: {'old': old.get(path), 'new': new.get(path)} for path in sorted(old.keys() | new.keys()) if old.get(path) != new.get(path)}
        save(AREA / 'archive-diff.json', differences)
        original_script = archive_script(original_pin)
        require(NEW_ROUTE not in original_script and original_script.count(OLD_ROUTE) == 1, 'old public archive lacks expected bundled route')
        expected = original_script.replace(OLD_ROUTE, NEW_ROUTE + OLD_ROUTE)
        require(set(differences) == {SCRIPT} and differences[SCRIPT]['old']['executable'] == differences[SCRIPT]['new']['executable'], 'tools archive diff must be exactly the one verifier entry')
        require(archive_script(candidate_pin) == expected, 'public verifier entry differs from the intended four-line addition')
        build_judge(AREA / 'candidate')
        # Installing the candidate replaces tools/, including the Lake configurations used by alpha.7.
        command(AREA / 'candidate', 'prepare-alpha7', ['make', 'lean-report-prepare',
                'LEAN_TARGETS=' + PROTECTED_ROOT], timeout=600)
        check_protected('alpha.7', protected_report, control=True)
        VERIFIER.write_bytes((AREA / 'repair.toml').read_bytes())
        command(AREA, 'install-repair', ['mise', 'install', 'http:trureturing-lean-emission'])
        check_protected('candidate', protected_report)
        outcomes.append(stage('candidate', AREA / 'candidate'))
        before = PIN.read_bytes(), sha(ROOT / SCRIPT), sha(ROOT / CLI), sha(ROOT / SCRIBE), sha(PRODUCER)
        VERIFIER.unlink()
        check_protected('rollback', protected_report)
        outcomes.append(stage('rollback', AREA / 'rollback'))
        require(before == (PIN.read_bytes(), sha(ROOT / SCRIPT), sha(ROOT / CLI), sha(ROOT / SCRIBE), sha(PRODUCER)), 'rollback changed more than verifier selection')
        parity = compare()
        required_modes = {'original', 'alpha.7', 'candidate', 'rollback'}
        protected_parity = not protected_errors and set(protected) == required_modes and compare_protected(protected)
        success = parity and protected_parity and all(not row['errors'] for row in outcomes)
        save(AREA / 'result.json', dict(outcomes=outcomes, comparisons_passed=parity, shared_cache=shared_cache,
             isolated_cache=json.loads((AREA / 'isolated-cache/restore-stats.json').read_bytes()),
             protected=protected, protected_errors=protected_errors, protected_parity=protected_parity,
             repair_tested='candidate' in protected, control_success=protected_parity, success=success))
        require(protected_parity, 'protected comparison failed; inspect evidence')
        require(success, 'emission comparison failed; inspect evidence')
        print('EMISSION_COMPARISON_OK', flush=True)
    finally:
        VERIFIER.write_bytes(verifier)
        # The worktree is disposable; retain candidate archive and build for diagnostics.
        PIN.write_bytes((AREA / 'original-pin.json').read_bytes())
        if not (AREA / 'result.json').exists():
            save(AREA / 'result.json', dict(outcomes=outcomes, shared_cache=shared_cache, protected=protected,
                                           protected_errors=protected_errors, success=False, completed=False))


if __name__ == '__main__':
    require(len(sys.argv) == 2 and sys.argv[1] in ('setup', 'plan', 'restored', 'exercise'), 'usage: replay.py setup|plan|restored|exercise')
    {'setup': setup, 'plan': plan, 'restored': restored, 'exercise': exercise}[sys.argv[1]]()
