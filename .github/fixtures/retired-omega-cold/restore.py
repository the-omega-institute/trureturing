"""Exercise the host's official published compiler readers using the original push inputs."""
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def installed(targets):
    result = {}
    for directory in (Path('.lake/build'), Path('Reg/.lake/build'), Path('.lake/packages/omegamath/.lake/build'),
                      Path('tools/lean-inspector/.lake/build')):
        base = directory / 'lib/lean'
        result[str(directory)] = {
            name: sha(path) for name in targets
            if (path := base.joinpath(*name.split('.')).with_suffix('.olean')).is_file()
        }
    return result

def recover(out, expected, run, state, result):
    marker = out / 'compiler-version'
    targets = out / 'consumer-targets.txt'
    names = expected['targets']
    assert len(names) == len(set(names)) == 138
    targets.write_text(''.join(name + '\n' for name in names))
    select = ['mise', '-C', 'Meta/omega-compiler-publication', 'exec', 'http:trureturing-omega-audit-profile',
              'http:chrono-host-release', 'http:chrono-harness', '--', 'trureturing-omega-audit-profile',
              'write-compiler-version', str(marker)]
    selected = run('select-version', select)
    version = marker.read_text().strip() if marker.exists() else None
    result['published_modules'] = evidence = dict(selected=version, targets_sha256=sha(targets), installed_before=installed(names))
    os.environ['LEAN_CACHE_OBSERVE'] = '1'
    assert os.environ.get('GITHUB_EVENT_NAME') != 'pull_request'
    reader = Path('tools/scripts/worktree/lean_module_cache.py')
    if reader.exists() and selected == 0 and version:
        assert re.fullmatch('lean-modules-[0-9a-f]{40}', version)
        evidence['reader_sha256'] = sha(reader)
        assert evidence['reader_sha256'] == '7b12351d11d7642ddc7971eb7f30258062d36ec7e55f583f10f197bcc59dcb77'
        assert not Path('Meta/tools-release.json').exists() and not Path('tools/.release-sha256').exists()
        evidence['reader_profile'] = 'Meta/lean-cache-ensure/mise.toml'
        evidence['route'] = 'omega-batch/restore-published'
        command = ['env', 'INPUT_VERSION=' + version, 'INPUT_TARGETS-FILE=' + str(targets), 'INPUT_LAKE-SEED=false',
                   'node', '.github/actions/lean-cache-shards/run.mjs', 'restore-published']
    else:
        evidence['route'] = 'current/restore-compilers'
        evidence['reader_profile'] = 'Meta/hosted-compiler-restore/mise.toml'
        root = str(Path.cwd())
        runtime = 'trureturing-compiled-judge-runtime'
        command = ['mise', '-C', 'Meta/hosted-compiler-restore', 'exec', 'http:' + runtime, '--',
                   '/usr/bin/env', '-C', root, runtime, '--host-root', root, 'restore-compilers', str(targets)]
    evidence['restore_exit'] = run('restore-compilers', command)
    evidence['installed_after'] = installed(names)
    evidence['state_after_restore'] = state()
    rows = []
    for suffix in ['stdout','stderr']:
        path = out / ('restore-compilers.' + suffix)
        for line in path.read_text(errors='replace').splitlines():
            payload = line[line.find('{'):] if '{' in line else ''
            try: datum = json.loads(payload)
            except ValueError: continue
            if isinstance(datum,dict):
                rows.append(datum)
    evidence['receipts'] = [datum for datum in rows if 'requested' in datum or 'source' in datum]
    evidence['reasons'] = dict(Counter(str(item.get('reason')) for item in rows if item.get('module')))
    (out/'module-observations.json').write_text(json.dumps(rows,indent=2)+'\n')
