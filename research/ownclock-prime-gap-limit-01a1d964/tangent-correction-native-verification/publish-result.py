import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

out = Path(__file__).resolve().parent
root = Path('/Users/macstudio/omega/trureturing-01a1d964')
attempt = Path('/Users/macstudio/.sshx/6b02e907521fc1b8eb329d6b/attempt-1')
base = '6bcee1cb8b2ab6cc20f1259a75a8cd21e59f84ca'
assert Path.cwd() == root
assert subprocess.check_output(['git', 'rev-parse', 'HEAD']).decode().strip() == base
assert subprocess.check_output(['git', 'diff', '--cached', '--name-only']) == b''

def sha(path):
    with path.open('rb') as file:
        return hashlib.file_digest(file, 'sha256').hexdigest()

def git(*args):
    return subprocess.check_output(['git', *args])

def ref(path):
    return {'path': str(path), 'sha256': sha(path)}

def read(path):
    return json.loads(path.read_bytes())

complete = len(sys.argv) == 1
exits = {p.stem: int(p.read_text()) for p in sorted((out / 'logs').glob('*.exit'))}
required = ('donor-seed', 'lean-accepted', 'freeze-prepare', 'freeze-report', 'pre-align',
            'ledger-report', 'deposit-header', 'ledger-align', 'ledger-frozen-FixedLayerAggregate',
            'ledger-frozen-FixedLayerFiniteActivation', 'ledger-frozen-FixedPriceMinimizerClock',
            'ledger-frozen-FixedPriceTangentCorrection', 'emit', 'final-plan', 'report-scope',
            'affected-prepare', 'affected-report', 'content-check', 'check-current',
            'diff-check', 'final-verify')
if complete:
    assert all(exits[s] == 0 for s in required)
    assert exits['check-delta'] in (0, 3)
    verification = read(out / 'verification.json')
    delta = json.loads((out / 'logs/check-delta.log').read_text().splitlines()[-1])
    assert all(d['AdmissionEffect'] != 1 for d in delta['diagnostics'])
else:
    verification = read(out / 'logs/pre-align.log') if exits.get('pre-align') == 0 else None
    delta = None

tracked = git('diff', '--name-only', '-z', base, '--')
untracked = git('ls-files', '--others', '--exclude-standard', '-z')
paths = sorted({Path(p.decode()) for p in (tracked + untracked).split(b'\0') if p})
assert paths and all(p.is_file() for p in paths), paths
if complete:
    assert len(paths) == 9, paths

patch = out / 'tangent-correction.patch'
with patch.open('wb') as file:
    file.write(git('diff', '--binary', '--full-index', base, '--'))
    for p in (Path(path.decode()) for path in untracked.split(b'\0') if path):
        result = subprocess.run(['git', 'diff', '--no-index', '--binary', '--full-index',
                                 '/dev/null', str(p)], capture_output=True, check=False)
        assert result.returncode == 1 and result.stdout and not result.stderr, p
        file.write(result.stdout)
subprocess.run(['git', 'apply', '--reverse', '--check', str(patch)], check=True)
subprocess.run(['git', 'apply', '--reverse', '--check', '--whitespace=error', str(patch)], check=True)
source = {}
for path in paths:
    target = out / 'source' / path
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(path, target)
    assert sha(path) == sha(target)
    source[str(path)] = ref(target)

manifest = out / 'evidence.sha256'
with manifest.open('w') as file:
    for item in sorted(p for p in out.rglob('*') if p.is_file() and p != manifest):
        file.write(f'{sha(item)}  {item.relative_to(out)}\n')
subprocess.run(['shasum', '-a', '256', '-c', str(manifest)], cwd=out, check=True,
               stdout=subprocess.DEVNULL)

result = {
    'stage': 'implementation',
    'verdict': 'no-verdict-required',
    'status': 'implemented_compiled_registered_and_frozen_locally' if complete else 'partial',
    'base': base,
    'base_merge': 33231,
    'worktree': str(root),
    'git_common_dir': '/Users/macstudio/omega/trureturing/.git',
    'proof': {
        'scope': 'Unconditional as P tends to infinity on Nat.primesLE P; the theorem statement is byte-identical to the port.',
        'proof_shape': 'content',
        'admission_basis': 'escape-witness',
        'escape_witness': 'Exact nonlinear integer attainment follows by minimizing over a finite product of exponent bounds on the all-ones sublevel. This minimizer gives the upper curvature bound and is used on the live path through the moving-price clock theorem.',
        'clock_reuse': 'The same merged fixed_price_minimizer_clock_tendsto is applied to an exact prefix-price minimizer and an exact nonlinear integer minimizer at its own price.',
        'own_price_error': 'Eventually 0 ≤ 1 − ownPrice/prefixPrice ≤ 4·prefixEll·integerInfimum. Both sides enter the squeeze for the price ratio.',
        'curvature': 'The remainder at the prefix-price minimizer is a lower bound for V−I, and the remainder at the nonlinear integer minimizer is an upper bound. Both normalized remainders tend to one.',
        'port_changes': 'Local elaboration fixes, a module docstring, and cleanup of deprecated or redundant tactics.',
    },
    'verification': {
        'stages': exits,
        'frozen_updated': [p for p in source if p.startswith('Golden/Frozen/state/')],
        'importers': read(out / 'importers.json'),
        'delta_diagnostics': delta['diagnostics'] if delta else None,
    },
    'artifacts': {
        'directory': str(out),
        'source': source,
        'patch': ref(patch),
        'sha256_manifest': ref(manifest),
        'reports': {name: ref(out / name) for name in ('affected.report.json', 'freeze.report.json', 'ledger.report.json')
                    if (out / name).is_file()},
    },
    'publication': {'commits': 0, 'pushes': 0, 'extra_worktrees': 0, 'controller_owned': True},
}
if verification:
    result['theorem'] = verification['theorem']
    result['registration'] = verification['registration']
    result['verification']['visibility_migrations'] = verification['visibility_migrations']
    result['verification']['duplicate_check'] = verification['duplicate_check']
    if complete:
        result['verification']['report_targets'] = verification['report_targets']
        result['verification']['report_modules'] = verification['compile_report_modules']
        result['verification']['frozen_pins_verified'] = verification['frozen_pins_verified']
if not complete:
    result['blocker'] = sys.argv[1]

def publish(name, data):
    tmp = attempt / (name + '.tmp')
    with tmp.open('wb') as file:
        file.write(data)
        file.flush()
        os.fsync(file.fileno())
    tmp.replace(attempt / name)

envelope = {'conclusion': result, 'log_ref': str(attempt / 'worker.stdout.log')}
publish('result.json', (json.dumps(envelope, indent=2, ensure_ascii=False, allow_nan=False) + '\n').encode())
assert read(attempt / 'result.json') == envelope
publish('completion.sentinel', b'complete\n')
