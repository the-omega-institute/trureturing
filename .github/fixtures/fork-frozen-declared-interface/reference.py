#!/usr/bin/env python3
"""Run the documented outer entry against the same release and real Lean inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import subprocess
import sys
import tomllib

ENTRY = 'skills/lean-fork-contribute/scripts/check.py'
ARENA = 'D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena'
MARKDOWN = Path('Blueprint/' + ARENA.replace('.', '/') + '.md')
AUDIT = Path('Meta/fork-audit/mise.toml')
FROZEN = Path('Meta/fork-frozen/mise.toml')
INTERFACE = Path('.config/mise/conf.d/reg-interface.toml')
REPORT = Path('.lake/build/stratalint/scoped-lean-report.json')
AGGREGATE = Path('Meta/tools-release.json')
STAMP = Path('tools/.release-sha256')
CACHE = Path('build/tools-releases')
TOOL = 'http:trureturing-scribe-fork-audit'
MISSING = 'required dependency_sources registration has no files: tools/lean-inspector-interface/**/*.lean'
PLATFORMS = {('Linux', 'aarch64'): ('linux-arm64', 'linux-aarch64', 'so'),
             ('Darwin', 'arm64'): ('macos-arm64', 'macos-aarch64', 'dylib')}


def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def git(*args):
    return subprocess.check_output(['git', *args], text=True).strip()


def state():
    return dict(pin=AGGREGATE.exists(), stamp=STAMP.exists(), tools=Path('tools').is_dir(),
                tools_entries=sorted(path.name for path in Path('tools').glob('*')),
                archives=sorted(path.name for path in CACHE.glob('*.tar.gz')))


def status():
    return subprocess.check_output(['git', 'status', '--porcelain', '--untracked-files=all'],
                                   text=True).splitlines()


def pins():
    return {name: digest(name) for name in git('ls-files', 'Meta/*/mise.toml',
            '.config/mise/conf.d/*.toml').splitlines() if Path(name).exists()}


def package(release):
    family, artifact, suffix = PLATFORMS[platform.system(), platform.machine()]
    config = tomllib.loads(AUDIT.read_text())['tools'][TOOL]
    pin = config['platforms'][family]
    name = f'trureturing-scribe-fork-audit-{artifact}.tar.gz'
    assert pin['url'].endswith(f'/{release["tag"]}/{name}')
    assert pin['checksum'] == 'sha256:' + release['files'][name]
    subprocess.run(['mise', '-C', AUDIT.parent, 'install', TOOL], check=True)
    command = Path(subprocess.check_output(['mise', '-C', AUDIT.parent, 'which',
                   'trureturing-scribe-fork-audit', '--tool', TOOL], text=True).strip())
    native = digest(command.parent.parent / 'lib' / f'libtrureturing_fork_audit_policy.{suffix}')
    assert native == release['jobs'][artifact]['native_sha256']
    return dict(pin=pin, native=native, source=release['source'])


def trace_dotnet(output):
    real = Path(shutil.which('dotnet')).resolve()
    bindir = output / 'bin'
    bindir.mkdir()
    wrapper = bindir / 'dotnet'
    wrapper.write_text('#!/bin/sh\n'
        'printf "%s\\t" "$@" >> "$FORK_TRACE"\nprintf "\\n" >> "$FORK_TRACE"\n'
        'if [ "$#" -eq 3 ] && [ "$2" = fork-audit ]; then\n'
        '  printf "%s\\n" "${SCRIBE_LEAN_INTERFACE_INVENTORY:-}" >> "$FORK_TRACE"\n'
        '  if [ -n "$FORK_CAPTURE" ]; then\n'
        '    ' + shlex.quote(sys.executable) + ' -I -B ' + shlex.quote(__file__) +
        ' --capture "$3" "$FORK_CAPTURE" || exit $?\n'
        '  fi\nfi\nexec ' + shlex.quote(str(real)) + ' "$@"\n')
    wrapper.chmod(0o755)
    os.environ['PATH'] = str(bindir) + os.pathsep + os.environ['PATH']


def capture(request, target):
    target.mkdir()
    contents = json.loads(request.read_bytes())
    report = Path(contents['Report'])
    dest = target / report.name
    shutil.copyfile(report, dest)
    shutil.copyfile(report.with_suffix('.json.materials.zip'), dest.with_suffix('.json.materials.zip'))
    shutil.copytree(contents['Baseline'], target / 'baseline')
    contents.update(Report=str(dest), Baseline=str(target / 'baseline'))
    (target / 'request.json').write_text(json.dumps(contents))


def execute(output, label, revision, *, expected, message, archived=None):
    before = state()
    dirty = status()
    assert not before['pin'] and not before['stamp'] and not before['archives'], before
    log = output / f'{label}.log'
    trace = output / f'{label}.trace'
    env = os.environ | dict(FORK_TRACE=str(trace), FORK_CAPTURE=str(archived or ''))
    args = [sys.executable, ENTRY, '--repository', str(Path.cwd()), '--base', revision, '--module', ARENA]
    with log.open('wb') as stream:
        run = subprocess.run(args, env=env, stdout=stream, stderr=subprocess.STDOUT)
    contents = log.read_text(errors='replace')
    after = state()
    row = dict(head=git('rev-parse', 'HEAD'), exit=run.returncode, args=args,
               status_before=dirty, status_after=status(),
               before=before, after=after, report=digest(REPORT) if REPORT.is_file() else None,
               observations=[line for line in contents.splitlines()
                             if line.startswith(('FORK_AUDIT', 'content-check:', 'markdown:'))])
    (output / f'{label}.json').write_text(json.dumps(row, indent=2) + '\n')
    assert run.returncode == expected and message in contents, (label, run.returncode, contents[-4500:])
    assert ('FORK_CHECK_OK' in contents) == (expected == 0)
    assert not after['pin'] and not after['stamp'] and not after['archives'], after
    if expected == 0:
        assert after['tools'] and (Path('tools/lean-inspector-interface')).is_dir(), after
        assert row['report'] and 'SCOPED_LEAN_REPORT path=' in contents
    produced = set(row['status_after']) - set(dirty)
    if produced:
        assert produced == {' M ' + str(MARKDOWN)} or produced == {'M ' + str(MARKDOWN)}, produced
        (output / f'{label}-generated-markdown.patch').write_text(git('diff', '--', str(MARKDOWN)))
        git('restore', '--', str(MARKDOWN))
    return row


def archived_replay(output, archived, rows):
    trace = (output / 'frozen-pin-removed.trace').read_text()
    inventory, = [line for line in trace.splitlines()
                  if line.endswith('/trureturing-interface-inventory') and '\t' not in line]
    assert Path(inventory).name == 'trureturing-interface-inventory'
    sources = json.loads(subprocess.check_output([inventory, '--ledger-sources', Path.cwd()]))
    assert sources and all(item['path'].startswith('tools/lean-inspector-interface/') for item in sources)
    assert len({item['path'] for item in sources}) == len(sources)
    command = ['mise', '-C', str(AUDIT.parent.absolute()), 'exec', TOOL, '--',
               'trureturing-scribe-fork-audit', 'fork-audit', str(archived / 'request.json')]
    env = os.environ | dict(SCRIBE_LEAN_INTERFACE_INVENTORY=inventory,
                            FORK_TRACE=str(output / 'archived.trace'), FORK_CAPTURE='')
    # Keep the compiler-produced report and material ZIP byte-for-byte.
    archive = archived / REPORT.name
    report_hash = digest(archive)
    material_hash = digest(archive.with_suffix('.json.materials.zip'))
    assert report_hash == rows['frozen-pin-removed']['report']
    with (output / 'archived.log').open('wb') as log:
        run = subprocess.run(command, env=env, stdout=log, stderr=subprocess.STDOUT)
    diagnostics = (output / 'archived.log').read_text(errors='replace')
    assert run.returncode == 0 and all(line in diagnostics for line in rows['frozen-pin-removed']['observations'])
    return dict(exit=run.returncode, report=report_hash, materials=material_hash,
                sources={item['path']: hashlib.sha256(bytes(item['bytes'])).hexdigest() for item in sources})


def replay(plan, output, *, skip_regression=False):
    assert sys.version_info >= (3, 12)
    output.mkdir(parents=True)
    trace_dotnet(output)
    rows = {}
    regression, candidate, rollback = (plan[key] for key in ('regression', 'candidate', 'rollback'))
    release = plan['publication']
    if not skip_regression:
        git('switch', '--quiet', '--detach', regression)
        assert not status()
        package(release)
        assert not any(state()[key] for key in ('pin', 'stamp', 'archives', 'tools')), state()
        rows['regression'] = execute(output, 'regression', regression, expected=1, message=MISSING)
        assert 'fork-frozen-inputs' not in (output / 'regression.trace').read_text()
        assert rows['regression']['report']
        if Path('tools').exists():
            Path('tools').rename(output / 'regression-component-tools')
    git('switch', '--quiet', '--detach', candidate)
    assert not status()
    doc = Path(ENTRY).parents[1] / 'SKILL.md'
    block, = [block for block in re.findall(r'```sh\n(.*?)\n```', doc.read_text(), re.S)
              if f'python3 {ENTRY} ' in block]
    assert 'make install-tools' not in block and '--base "$CONTRIBUTION_BASE"' in block
    assert not any(state()[key] for key in ('pin', 'stamp', 'archives', 'tools')), state()
    installed = package(release)
    original = pins()
    rows['candidate'] = execute(output, 'candidate', candidate, expected=1, message=MISSING)
    assert '\tfork-frozen-inputs\t' in (output / 'candidate.trace').read_text()
    assert 'truth-export: EOF' in (output / 'candidate.log').read_text()
    assert rows['candidate']['report'] and not status()

    git('switch', '--quiet', '--detach', rollback)
    assert not status() and not FROZEN.exists()
    assert git('diff', '--name-only', candidate, rollback) == str(FROZEN)
    assert pins() == {name: value for name, value in original.items() if name != str(FROZEN)}
    archived = output / 'archive'
    rows['frozen-pin-removed'] = execute(output, 'frozen-pin-removed', rollback,
                                         expected=0, message='FORK_CHECK_OK', archived=archived)
    assert '\tfork-frozen-inputs\t' not in (output / 'frozen-pin-removed.trace').read_text()
    assert rows['frozen-pin-removed']['report'] == rows['candidate']['report']
    archived_result = archived_replay(output, archived, rows)
    audit_pin = AUDIT.read_bytes()
    rollback_pins = pins()
    try:
        AUDIT.unlink()
        assert pins() == {name: value for name, value in rollback_pins.items() if name != str(AUDIT)}
        rows['audit-pin-removed'] = execute(output, 'audit-pin-removed', rollback, expected=1,
                                             message='missing required fork audit pin')
    finally:
        AUDIT.write_bytes(audit_pin)
    assert pins() == rollback_pins and not status()
    git('switch', '--quiet', '--detach', candidate)
    assert pins() == original and not status()
    rows['frozen-pin-restored'] = execute(output, 'frozen-pin-restored', candidate,
                                          expected=1, message=MISSING)
    assert '\tfork-frozen-inputs\t' in (output / 'frozen-pin-restored.trace').read_text()
    assert rows['frozen-pin-restored']['report'] == rows['candidate']['report']
    result = dict(platform=platform.system(), machine=platform.machine(), package=installed,
                  regression=regression, candidate=candidate, rollback=rollback, rows=rows,
                  archived=archived_result)
    (output / 'results.json').write_text(json.dumps(result, indent=2) + '\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--capture', nargs=2, type=Path)
    parser.add_argument('--in-place', action='store_true')
    parser.add_argument('--skip-regression', action='store_true')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--plan', type=Path)
    args = parser.parse_args()
    if args.capture:
        capture(*args.capture)
        return
    plan = json.loads((args.plan or Path(__file__).parent / 'outer-plan.json').read_bytes())
    runner_temp = Path(os.environ.get('RUNNER_TEMP', str(Path.cwd())))
    output = (args.output or runner_temp / 'fork-audit-results').resolve()
    if not args.in_place:
        host = runner_temp / 'linked-outer-audit'
        start = Path.cwd()
        subprocess.run(['git', 'worktree', 'add', '--detach', host, plan['regression']], check=True)
        if (start / '.lake').exists():
            shutil.move(start / '.lake', host / '.lake')
        os.chdir(host)
        os.environ['MISE_TRUSTED_CONFIG_PATHS'] = os.pathsep.join([str(start), str(host)])
        os.environ['LAKE_CACHE_DIR'] = str(host / '.lake/ci-artifact-cache')
    assert git('rev-parse', '--absolute-git-dir') != git('rev-parse', '--path-format=absolute', '--git-common-dir')
    replay(plan, output, skip_regression=args.skip_regression)


if __name__ == '__main__':
    main()
