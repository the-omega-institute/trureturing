#!/usr/bin/env python3
"""Exercise the report digest step with released indexes and one pin at a time."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import tempfile


def read(path):
    return json.loads(path.read_bytes())


def capture(body, workspace, index, source, profile, *, bundled):
    temp = workspace / 'runner'
    temp.mkdir(exist_ok=True)
    out = workspace / 'output'
    out.write_bytes(b'previous=kept\n')
    target = temp / 'module-index.json'
    target.unlink(missing_ok=True)
    if index is not None:
        target.write_bytes(index)
    env = os.environ.copy()
    env.pop('PYTHONPATH', None)
    env.update(GITHUB_WORKSPACE=str(workspace), RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(out),
               MISE_YES='1', PYTHONDONTWRITEBYTECODE='1')
    stem = workspace / 'release-workflow/Meta/staged-report-index-digest'
    if profile is not None:
        stem.mkdir(parents=True, exist_ok=True)
        (stem / 'mise.toml').write_bytes(profile.read_bytes())
    if bundled:
        env['PYTHONPATH'] = str(source / 'tools/scripts/worktree')
    process = subprocess.run(['bash', '-e', '-c', body], cwd=workspace, env=env, capture_output=True)
    return {'exit': process.returncode, 'output': out.read_text(),
            'error': process.stderr.decode(errors='replace').strip()}


def replay(config, fixture, inputs, old_sources):
    scripts = {name: (fixture / f'{name}.sh').read_text() for name in ('original', 'candidate')}
    old_pin = fixture / 'rollback.toml'
    pin = fixture / 'candidate.toml'
    matrix = []
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for source, expected in config['indexes'].items():
            index = (inputs / f'{source}-index.json').read_bytes()
            assert hashlib.sha256(index).hexdigest() == expected['sha256']
            staged = index + b'\n'
            fixture_cases = [
                ('staged', staged, expected['sha256'], 0),
                ('malformed', b'{"kind":', None, 1),
                ('missing', None, None, 1),
            ]
            for name, data, digest, exit_code in fixture_cases:
                expected_output = 'previous=kept\n' + (f'sha256={digest}\n' if digest else '')
                for mode, command, selected, bundled, code in [
                    ('original', 'original', None, True, exit_code),
                    ('candidate', 'candidate', pin, True, exit_code),
                    ('component-rollback', 'candidate', old_pin, True, 1),
                    ('component-restoration', 'candidate', pin, True, exit_code),
                    ('retired-original', 'original', None, False, 1),
                    ('retired-candidate', 'candidate', pin, False, exit_code),
                    ('retired-rollback', 'candidate', old_pin, False, 1),
                    ('retired-restoration', 'candidate', pin, False, exit_code),
                ]:
                    work = root / f'{source}-{name}-{mode}'
                    work.mkdir()
                    observed = capture(scripts[command], work, data, old_sources[source], selected, bundled=bundled)
                    assert observed['exit'] == code, observed
                    target = expected_output if code == 0 else 'previous=kept\n'
                    assert observed['output'] == target, observed
                    if mode == 'retired-original':
                        assert "No module named 'lean_generation_plan'" in observed['error'], observed
                    if mode in ('component-rollback', 'retired-rollback'):
                        assert 'usage: trureturing-compiler-publication' in observed['error'], observed
                    matrix.append(dict(source=source, case=name, mode=mode, **observed))
        source = old_sources['current']
        odd = '{"z":{"𐀀":2,"é":"😀","":1,"a":"\\n\\u007f"}, "a":[3,true,null]}\n'.encode()
        compact = json.dumps(json.loads(odd), sort_keys=True, separators=(',', ':')).encode()
        expected = 'previous=kept\nsha256=' + hashlib.sha256(compact).hexdigest() + '\n'
        for mode, command, selected, bundled in [
            ('unicode-original', 'original', None, True),
            ('unicode-candidate', 'candidate', pin, False),
        ]:
            work = root / mode
            work.mkdir()
            result = capture(scripts[command], work, odd, source, selected, bundled=bundled)
            assert result['exit'] == 0 and result['output'] == expected, result
            matrix.append(dict(mode=mode, **result))
        numerical_cases = {
            'wide-positive': b'{"bytes":18446744073709551616}',
            'wide-negative': b'{"n":-9223372036854775809}',
            'numeric-representation': b'{"values":[-0,-0.0,1e-7,1.0,1e20]}',
            'escaped-surrogates': br'{"\ud800":"\udfff","\ud83d\ude00":true}',
            'duplicate-and-order': br'{"\ue000":0,"k":0,"\ud800":2,"k":1}',
            'control-and-astral': br'{"text":"A\u0000\u007f\ud83e\uddec"}',
        }
        for name, payload in numerical_cases.items():
            wire = json.dumps(json.loads(payload), sort_keys=True, separators=(',', ':')).encode()
            expected = 'previous=kept\nsha256=' + hashlib.sha256(wire).hexdigest() + '\n'
            for mode, command, selected, bundled in [('original', 'original', None, True),
                                                        ('candidate', 'candidate', pin, False)]:
                work = root / (name + '-' + mode)
                work.mkdir()
                observed = capture(scripts[command], work, payload, source, selected, bundled=bundled)
                assert observed['exit'] == 0 and observed['output'] == expected, (name, observed)
                matrix.append(dict(case=name, mode=mode, **observed))
    return {'system': platform.system(), 'machine': platform.machine(),
            'lane': config['lane'], 'candidate': config['candidate'], 'observations': matrix}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixture', type=Path)
    parser.add_argument('inputs', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--old-tools', type=Path)
    args = parser.parse_args()
    fixture = args.fixture.resolve()
    config = read(fixture / 'config.json')
    if args.old_tools:
        sources = {name: args.old_tools.resolve() / name for name in config['indexes']}
    else:
        sources = dict.fromkeys(config['indexes'], Path.cwd() / 'digest-original-tools')
    result = replay(config, fixture, args.inputs, sources)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, ensure_ascii=True, indent=2) + '\n')
    print(f"{result['system']} {result['machine']} {len(result['observations'])} observations")


if __name__ == '__main__':
    main()
