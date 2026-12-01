from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
from shutil import copy2, copytree
import subprocess
import sys

wt = Path.cwd()
evidence = Path(__file__).resolve().parent
research = Path('/Users/macstudio/omega/research/rh-formalization-20261101/ownclock-prime-gap-limit-01a1d964')
durable = research / 'fixed-layer-finite-native-verification'
attempt = Path('/Users/macstudio/.sshx/6b029457dc0fabf585b5b12a/attempt-1')
module_path = Path('D5/S3/Arith/Robin/PriceRecord/FixedLayerFiniteActivation.lean')
base = '021ed2e2207735579076bbfebf11b9075f980833'

def git(*args):
    return subprocess.check_output(['git', *args], text=True).strip()

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + '\n').encode()

def atomic(path, content):
    temporary = path.with_name(path.name + '.tmp')
    with temporary.open('xb') as handle:
        handle.write(content)
    temporary.replace(path)

verification = json.loads((evidence / 'verify-final.log').read_text())
checks = {}
for item in sorted(evidence.glob('*.exit')):
    stem = item.stem
    log = evidence / (stem + '.log')
    command = evidence / (stem + '.command')
    manifest = evidence / (stem + '.sha256')
    checks[stem] = {
        'exit_code': int(item.read_text()),
        'log_ref': str(durable / log.name),
        'log_sha256': sha(log),
    }
    if command.exists():
        checks[stem]['command'] = command.read_text().strip()
    if manifest.exists():
        checks[stem]['source_hash_manifest'] = str(durable / manifest.name)

for label in ('donor-seed-07','build-04','report','emit','deposit-header-02','freeze',
              'verify-final','filemap-02','source-final','ci-scope','check-current-03'):
    assert checks[label]['exit_code'] == 0, (label, checks[label])
assert checks['check-delta']['exit_code'] in (0,3)
delta_summary = json.loads((evidence/'check-delta.log').read_text().splitlines()[-1])
assert all(d['RuleId']['Value'] == 'SL-022' for d in delta_summary['diagnostics']
           if d['AdmissionEffect'] != 0)
assert git('rev-parse','HEAD') == base
common = git('rev-parse','--path-format=absolute','--git-common-dir')
assert common == '/Users/macstudio/omega/trureturing/.git'

paths = verification['source_sha256']
assert git('diff','--name-only') == ''
assert git('ls-files','--others','--exclude-standard') == ''
assert sorted(git('diff','--cached','--name-only').splitlines()) == sorted(paths)
artifacts = []
for name,digest in paths.items():
    source = Path(name)
    assert sha(source) == digest
    saved = durable / 'source' / source
    saved.parent.mkdir(parents=True,exist_ok=True)
    copy2(source,saved)
    assert sha(saved) == digest
    artifacts.append(dict(path=name,sha256=digest,durable_copy=str(saved)))
for path in evidence.iterdir():
    if path.is_file():
        copy2(path,durable/path.name)
    elif path.name.endswith('.json.logs'):
        copytree(path,durable/path.name,dirs_exist_ok=True)

reviews = {}
for name in ('prefreeze','prefreeze-final','prefreeze-settle'):
    file = evidence / (name + '.response')
    if file.exists() and file.stat().st_size:
        reviews[name] = json.loads(file.read_text())
settled = reviews.get('prefreeze-settle', {})
assert settled.get('result') == 'pass', reviews
assert all(paths[path] == digest for path, digest in settled['sha256'].items())

dependencies = []
for path, uses in [
    ('D5/S3/Arith/GoldenResourceOptimalInteger', ['goldenLayerMarginal','golden_layer_strict_decrease']),
    ('D5/S3/Arith/Robin/PriceRecord/BoundaryPrimePrice',
     ['integer_gap_attained','benefit_log','probability','probability_mem','priceObjective']),
    ('D5/S3/Arith/Robin/PriceRecord/FixedSupportIntegerActivationEnvelope',
     ['eulerTerm','supportedAdmissible','linearCost']),
    ('D5/S3/Arith/Robin/PriceRecord/OwnClockFixedSupport',['primeSupport']),
]:
    state = Path(f'Golden/Frozen/state/{path}.lean.json')
    dependencies.append(dict(module=path,suppliers=uses,
        module_statement_id=json.loads(state.read_text())['statement_id'] if state.exists() else None))

result = {'conclusion': {
    'stage': 'implementation',
    'status': 'implemented_compiled_registered_and_frozen_locally',
    'worktree': str(wt),
    'git_common_dir': common,
    'protected_base': base,
    'origin_dev_at_handoff': git('rev-parse','origin/dev'),
    'theorems': [
        {'gid': str(module_path.with_suffix('')) + '.capped_minimum_isLeast',
         'statement': 'For prime p, every real charge q and every natural K ≥ 1, the exact Euler term at K plus the clipped marginal sum over 2 ≤ j ≤ K is the least element of the image of localCost p q on exponents 1 through K, including attainment.',
         'proof_shape': 'content'},
        {'gid': str(module_path.with_suffix('')) + '.fixed_price_omitted_layers',
         'statement': 'For a finite prime support S, positive λ, m ≥ 2, and every cap K(p) ≥ m on S, the full supported integer linearCost infimum minus the sum of clipped exact marginals through m is between zero and the sum of (K(p) − m) λ log p + eulerTerm p (K(p)).',
         'proof_shape': 'content'},
    ],
    'admission_basis': 'escape-witness',
    'escape_witness': 'The capped theorem constructs the last strictly profitable exponent and proves its exact cost by telescoping. The supported estimate uses this attaining exponent in the upper bound and a comparison against every admissible exponent in the lower bound.',
    'proof_details': {
        'mathematical_input': str(research / 'fixed-layer-pro-answer.txt'),
        'draft': str(research / 'fixed-layer-finite-source' / 'FixedLayerFiniteActivation.lean'),
        'independent_fixed_price_attainment': 'The finite-product attainment proof is a private helper consumed by the supported estimate.',
        'fixed_price_interface': 'fixedPriceMinimum is defined as sInf of the complete existing supported integer linearCost image. layerGain exposes the existing golden marginal times log p and the proof identifies it with the literal Euler difference.',
        'library_reuse': dependencies,
    },
    'declarations': verification['theorems'],
    'registrations': verification['registrations'],
    'freeze_state': verification['freeze_state'],
    'scoped_report': verification['scope'],
    'reused_ci_rule_report': json.loads((evidence/'rule-input.json').read_text()),
    'checks': checks,
    'prefreeze_review': reviews,
    'artifacts': artifacts,
    'handoff': {
        'staged_paths': sorted(paths), 'commit_created': False, 'published': False,
        'hosted_ci_run': False, 'delta_raw_exit': checks['check-delta']['exit_code'],
        'delta_interpretation': 'Raw exit 3 is protected-only SL-022 for the Scribe source, normalized by the repository CI wrapper.',
        'controller_owns_pr': True,
    },
    'cleanup': {
        'cold_cache_removed': not (evidence/'cold-cache').exists(),
        'worktree_retained_for_controller': True,
        'retention_reason': 'The controller needs the staged implementation and its scoped validation evidence.',
        'archived_before_sentinel': True,
    },
    'worktree_evidence': str(evidence),
    'completed_at_utc': datetime.now(timezone.utc).isoformat(),
}, 'log_ref': str(durable/'verify-final.log')}
assert set(result) == {'conclusion','log_ref'} and result['log_ref']
assert not (attempt/'result.json').exists() and not (attempt/'completion.sentinel').exists()
payload = encode(result)
atomic(durable/'result.json',payload)
atomic(attempt/'result.json',payload)
assert json.loads((attempt/'result.json').read_bytes()) == result
atomic(durable/'completion.sentinel',b'complete\n')
atomic(attempt/'completion.sentinel',b'complete\n')
