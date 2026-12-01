from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import subprocess

ev = Path(__file__).resolve().parent
root = ev.parent
attempt = Path('/Users/macstudio/.sshx/6b02871763c675fc72dcf5fe/attempt-1')
base = '1691f49c1d5198ff7cf7354f5f318d08184c6436'
lane = 'D5/S3/Arith/Robin/PriceRecord/'
module = lane + 'CubicActivationResidual'
name = 'integer_infimum_cubic_activation_residual'

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def git(*args):
    return subprocess.check_output(['git', *args], text=True).strip()

def atomic(path, payload):
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('wb') as out:
        out.write(payload)
        out.flush()
        import os
        os.fsync(out.fileno())
    temporary.replace(path)

def encode(data):
    return (json.dumps(data, ensure_ascii=False, allow_nan=False, indent=2) + '\n').encode()

def report(name):
    path = ev / name
    data = json.loads(path.read_text())
    return {
        'path': str(path), 'sha256': sha(path), 'schema': data['schema'],
        'modules': len(data['modules']),
        'declarations': sum(len(m['declarations']) for m in data['modules']),
        'facets': [
            {'path': str(facet), 'sha256': sha(facet)}
            for suffix in ('.sha256', '.input.attestation', '.provenance.json', '.materials.zip')
            for facet in [ev / (name + suffix)]
        ],
    }

checks = {}
for code_path in sorted(ev.glob('*.exit')):
    label = code_path.stem
    log = ev / (label + '.log')
    command = ev / (label + '.command')
    entry = {'exit_code': int(code_path.read_text()), 'log_ref': str(log), 'log_sha256': sha(log)}
    if command.exists():
        entry['command'] = command.read_text().strip()
    build_hash = ev / (label + '.sha256')
    if build_hash.exists():
        entry['source_hash_manifest'] = str(build_hash)
    checks[label] = entry

direct = [
    (lane + 'IntegerInfimumSecondOrder', ['actual_integer_infimum_second_order']),
    (lane + 'PrimeBoundarySecondOrder', ['pi_normalized']),
    (lane + 'QuantitativePrimeAbel', ['primeInterval', 'primeCount']),
    (lane + 'RealInfimumPrimeBoundary', ['prefixH', 'prefixEll', 'prefixPrice', 'prefixH_atTop', 'prefix_H_ratio']),
    (lane + 'FixedSupportIntegerActivationEnvelope', ['integerInfimum', 'activationSum', 'secondActivationSum', 'finite_integer_activation_envelope']),
    ('D5/S3/Arith/Robin/EulerLayerRootCorrection', ['prime_number_limits']),
]
dependencies = [
    {'module': path, 'suppliers': suppliers, 'module_statement_id':
     json.loads(Path(f'Golden/Frozen/state/{path}.lean.json').read_text())['statement_id']}
    for path, suppliers in direct
]

verification = json.loads((ev / 'verify-final.log').read_text())
manifest = json.loads((ev / 'source-sha256.json').read_text())
head = git('rev-parse', 'HEAD')
remote = git('rev-parse', 'origin/dev')
common = git('rev-parse', '--path-format=absolute', '--git-common-dir')
assert head == base and common == '/Users/macstudio/omega/trureturing/.git'
assert git('diff', '--name-only') == ''
assert sorted(git('diff', '--cached', '--name-only').splitlines()) == sorted(manifest)
assert git('status', '--short', '--untracked-files=normal').splitlines() == [
    'A  ' + path for path in sorted(manifest)]
artifacts = []
for path, digest in manifest.items():
    archived = ev / 'source' / path
    assert sha(path) == digest == sha(archived)
    artifacts.append({'path': path, 'sha256': digest, 'durable_copy': str(archived)})

source_review = json.loads((ev / 'prefreeze-review.response').read_text())
projection_review = json.loads((ev / 'projection-review.response').read_text())
assert source_review['result'] == projection_review['result'] == 'pass'
assert all(source_review['sha256'][path] == manifest[path] for path in manifest if path.endswith('.lean'))
essential = ['build-06', 'inspector-build', 'report-02', 'report-d5', 'deposit-header-03', 'emit-final',
             'freeze', 'filemap', 'source-final', 'verify-final', 'ci-scope']
assert all(checks[label]['exit_code'] == 0 for label in essential), checks
delta = checks['check-delta']['exit_code']
current = checks['check-current-final']['exit_code']
assert current in (0, 1, 2, 3) and delta in (0, 1, 2, 3)
status = ('implemented_compiled_registered_and_frozen_locally' if current == 0 and delta in (0, 3)
          else 'implemented_compiled_registered_and_frozen_with_validation_gap')
closure = verification['declaration']['axioms']
assert closure == ['Classical.choice', 'Quot.sound', 'propext']

result = {'conclusion': {
    'status': status,
    'stage': 'implementation',
    'worktree': str(Path.cwd()),
    'git_common_dir': common,
    'protected_base': base,
    'origin_dev_at_handoff': remote,
    'base_verified_after_merged_pr': 33138,
    'theorem': verification['declaration']['name'],
    'gid': module + '.' + name,
    'statement': verification['statement'],
    'proof_shape': 'content',
    'admission_basis': 'escape-witness',
    'escape_witness': {
        'declaration': 'finite_cubic_error',
        'claim': 'For real endpoints 1 < y ≤ z, uniform relative prime-counting error ≤ η, 0 ≤ η ≤ 1/4 and 1/log y ≤ η, the error in the normalized finite cubic tail from 1/2 is at most 4η + 2 y² log y/(z² log z).',
        'construction': 'Finite Abel summation with inclusive prime counts and a strict lower cutoff, followed by two signed integral bounds from the derivative of 1/(u² log u).',
        'live_proof_path': ['finite_cubic_abel', 'finite_cubic_error', 'prime_cubic_tail_uniform',
                            'prime_cubic_tail_tendsto', 'second_activation_cubic_limit', name],
    },
    'frozen_dependencies': dependencies,
    'declaration': verification['declaration'],
    'supporting_results': verification['supporting_results'],
    'registration': verification['registration'],
    'freeze_state': verification['freeze_state'],
    'proof_details': {
        'exact_first_activation_subtraction': True,
        'upper_endpoint': 'The prime tail ends at the actual cutoff P with strict lower endpoint t(P) and P/t(P) tending to infinity.',
        'branch_selection': 'The existing second-order theorem gives sqrt(H) * integerInfimum(primesLE P) → 0. This puts the infimum strictly below the lower-envelope radius, and the finite envelope supplies both bounds.',
        'packaging': 'One public theorem. The checked finite cubic tail and its moving-endpoint corollary stay in the same module as private helpers because this proof is their present consumer.',
    },
    'scoped_reports': [report('cubic.report.json'), report('cubic-d5.report.json')],
    'reused_ci_rule_report': json.loads((ev / 'rule-input.json').read_text()),
    'checks': checks,
    'prefreeze_review': {
        'source_review': source_review,
        'projection_review': projection_review,
        'projection_refinement': 'After independent review, the Scribe and regenerated projection make the eventual large-P condition explicit. The theorem and Reg source hashes match the independently reviewed bytes.',
    },
    'source_candidate': {
        'path': str(root / 'cubic-activation-source' / 'CubicActivationResidual.lean'),
        'sha256': sha(root / 'cubic-activation-source' / 'CubicActivationResidual.lean'),
        'ordinary_math_proof': str(root / 'cubic-activation-proof.txt'),
        'independent_ordinary_math_review': str(root / 'cubic-pro-answer.txt'),
    },
    'artifacts': artifacts,
    'handoff': {
        'staged_paths': sorted(manifest), 'commit_created': False, 'published': False,
        'hosted_ci_run': False, 'delta_raw_exit': delta, 'current_exit': current,
        'delta_interpretation': ('The CI runner normalizes protected-only delta exit 3 to success.'
                                 if delta == 3 else 'Raw result retained in the check evidence.'),
        'base_selection': 'The lane was synchronized at start. The local evidence is tied to that exact base while origin/dev advanced independently.',
    },
    'cleanup': {
        'archived_before_sentinel': True,
        'aborted_cold_attempt_removed_from_worktree': not Path('.lake-cubic-cold').exists(),
        'worktree_retained_for_runner': True,
        'retention_reason': 'The five staged files are the uncommitted implementation package. The existing runner owns cleanup.',
    },
    'native_evidence': str(ev),
    'completed_at_utc': datetime.now(timezone.utc).isoformat(),
}, 'log_ref': str(ev / 'verify-final.log')}

assert set(result) == {'conclusion', 'log_ref'} and result['log_ref']
assert result['conclusion']['source_candidate']['sha256'] == 'dee891afddd676a8f007d532a4b03d14b9eea4152a7bf7446460c2c4da046263'
payload = encode(result)
assert not (attempt / 'result.json').exists() and not (attempt / 'completion.sentinel').exists()
atomic(ev / 'result.json', payload)
atomic(attempt / 'result.json', payload)
assert json.loads((attempt / 'result.json').read_bytes()) == result
atomic(ev / 'completion.sentinel', b'complete\n')
atomic(attempt / 'completion.sentinel', b'complete\n')
