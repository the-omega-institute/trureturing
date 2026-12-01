import hashlib
import json
import mmap
import re
import subprocess
import sys
from pathlib import Path

out = Path(__file__).resolve().parent
base = '6bcee1cb8b2ab6cc20f1259a75a8cd21e59f84ca'
prefix = 'D5.S3.Arith.Robin.PriceRecord.'
module = prefix + 'FixedPriceTangentCorrection'
theorem = module + '.fixed_price_tangent_correction_tendsto'
owners = {
    prefix + 'FixedLayerAggregate': ('integer_loss_forms', 'eulerTerm_le_twice_power'),
    prefix + 'FixedLayerFiniteActivation': ('sum_local_minima_isLeast',),
}
standard = {'Classical.choice', 'Quot.sound', 'propext'}

def sha(data):
    return 'sha256:' + hashlib.sha256(data).hexdigest()

def repo(*args):
    return subprocess.check_output(['git', *args])

def read(path):
    return json.loads(path.read_bytes())

def modules(path):
    return {r['module']: r for r in read(path)['modules']}

def named(row, name):
    item, = [d for d in row['declarations'] if d['include_in_statement']
             and d['name'].rsplit('.', 1)[-1] == name]
    return item

def bindings(obj):
    if isinstance(obj, dict):
        if obj.get('key', {}).get('theorem') == theorem and 'state' in obj:
            yield obj
        for value in obj.values():
            yield from bindings(value)
    elif isinstance(obj, list):
        for value in obj:
            yield from bindings(value)

def state(row):
    ds = sorted((d for d in row['declarations'] if d['include_in_statement']),
                key=lambda d: (d['name_key'].encode('utf-16-be'), d['kind'], d['statement_id']))
    material = {
        'schema': 'module-statement-v1',
        'module_path': row['source_path'],
        'declarations': [{'kind': d['kind'], 'name_key': d['name_key'],
                          'statement_id': d['statement_id']} for d in ds],
    }
    encoded = (json.dumps(material, ensure_ascii=False, sort_keys=True) + '\n').encode()
    return {
        'statement_id': sha(b'trureturing:statement:v1\0' + encoded),
        'declarations': [{'declaration_name_key': d['name_key'], 'kind': d['kind']} for d in ds],
    }

phase = sys.argv[1]
assert repo('rev-parse', 'HEAD').decode().strip() == base
assert repo('rev-parse', '--git-common-dir').decode().strip() == '/Users/macstudio/omega/trureturing/.git'
report = out / ('affected.report.json' if phase == 'final' else 'freeze.report.json')
current = modules(report)
old = modules(out.parent / 'fixed-layer-aggregate-reuse-verification/affected.report.json')
old_clock = modules(out.parent / 'tangent-clock-reuse-verification/affected.report.json')
seen = {}
for key, names in owners.items():
    row = current[key]
    source = Path(row['source_path'])
    head_bytes = repo('show', f'{base}:{source}')
    assert old[key]['source_sha256'] == sha(head_bytes), key
    expected = head_bytes
    for name in names:
        expected, count = re.subn(rb'^private ((?:theorem|lemma) ' + name.encode() + rb'\b)',
                                  rb'\1', expected, flags=re.M)
        assert count == 1, name
        old_decl = named(old[key], name)
        new_decl = named(row, name)
        assert old_decl['name'].startswith('_private.') and new_decl['name'] == f'{key}.{name}'
        assert old_decl['type_sha256'] == new_decl['type_sha256'], name
        assert old_decl['axioms'] == new_decl['axioms'], name
        seen[name] = {'original': old_decl, 'public': new_decl}
    assert source.read_bytes() == expected, source

new = current[module]
src = Path(new['source_path'])
src_bytes = src.read_bytes()
port = (out.parent / 'tangent-correction-ported-source/FixedPriceTangentCorrection.lean').read_bytes()
assert sha(port) == 'sha256:3abf5b0e7253c1b37ae196e76b6eb3c62ad94e33507a1cb2ee1cc7019bfcefff'
statement = rb'^theorem fixed_price_tangent_correction_tendsto\s*:.*? := by'
assert re.search(statement, src_bytes, flags=re.M | re.S)[0] == re.search(statement, port, flags=re.M | re.S)[0]
assert src_bytes.count(b':= fixed_price_minimizer_clock_tendsto ') == 2
assert b'1 - q P \xe2\x89\xa4 4 * (prefixEll P * I P)' in src_bytes
assert b'hfa, hVa, hinteger, hIb' in src_bytes and b'hfb, hVa, hlinear, hIb' in src_bytes
assert re.search(rb'\b(sorry|admit|axiom)\b', src_bytes) is None
clock = prefix + 'FixedPriceMinimizerClock'
assert named(current[clock], 'fixed_price_minimizer_clock_tendsto') == named(
    old_clock[clock], 'fixed_price_minimizer_clock_tendsto')
decl = named(new, theorem.rsplit('.', 1)[-1])
assert decl['name'] == theorem and set(decl['axioms']) == standard
public = [d['name'] for d in new['declarations'] if d['kind'] == 'theorem' and
          d['include_in_statement'] and not d['name'].startswith('_private.')]
assert public == [theorem], public
for key in owners.keys() | {module, 'Reg.' + module}:
    row = current[key]
    assert not row['information_registration_errors'], key
    for item in row['declarations']:
        assert set(item['axioms']) <= standard and item['kind'] != 'axiom', item
audit, = list(bindings(current['Reg.' + module]['information_templates']))
assert audit['state'] == 'declared_validated' and audit['bridge_kind'] == 'source-equivalence', audit
assert audit['certificate']['evidence_ref'] and audit['certificate']['source_binding'], audit

names = re.findall(rb'^(?:private )?(?:lemma|theorem|def) (\w+)', src_bytes, flags=re.M)
patterns = [r'^[ \t]*(?:private |protected )?(?:theorem|lemma|def|abbrev)[ \t]+(?:'
            + '|'.join(n.decode() for n in names) + r')\b']
hits = subprocess.run(['rg', '-n', '--glob', '*.lean', '-e', patterns[0], 'D5'],
                      check=True, capture_output=True, text=True).stdout.splitlines()
assert all(hit.startswith(str(src) + ':') for hit in hits), hits
assert len(hits) == len(names)
candidates = {d['name']: d['type_sha256'] for d in new['declarations']
              if d['kind'] == 'theorem' and d['include_in_statement']}
collisions = []
for rows in (current, old, old_clock):
    for key, row in rows.items():
        if key == module or not key.startswith('D5.'):
            continue
        for d in row['declarations']:
            for name, fingerprint in candidates.items():
                if d['kind'] == 'theorem' and d['type_sha256'] == fingerprint:
                    collisions.append((name, d['name']))
assert not collisions, collisions

donor_report = Path('/Users/macstudio/omega/trureturing/.lake/build/stratalint/raw-lean-report.json')
with donor_report.open('rb') as file, mmap.mmap(file.fileno(), 0, access=mmap.ACCESS_READ) as donor:
    for name, fingerprint in candidates.items():
        needle = b'"type_sha256": "' + fingerprint.encode() + b'"'
        offset = donor.find(needle)
        while offset != -1:
            start = donor.rfind(b'"name": "', max(0, offset - 65536), offset)
            end = donor.find(b'"', start + len(b'"name": "'), offset)
            assert start >= 0 and end >= 0, name
            other = donor[start + len(b'"name": "'):end].decode()
            if other.startswith(('D5.', '_private.D5.')):
                collisions.append((name, other))
            offset = donor.find(needle, offset + len(needle))
assert not collisions, collisions

for row in current.values():
    assert row['source_sha256'] == sha(Path(row['source_path']).read_bytes()), row['source_path']
verification = {
    'base': base,
    'theorem': decl,
    'theorem_statement': re.search(statement, src_bytes, flags=re.M | re.S)[0].decode().removesuffix(' := by'),
    'port_sha256': sha(port),
    'final_source_sha256': sha(src_bytes),
    'visibility_migrations': seen,
    'registration': audit,
    'compile_report_modules': len(current),
    'report': str(report),
    'report_sha256': sha(report.read_bytes()),
    'duplicate_check': {'basename_hits': hits, 'new_theorem_type_fingerprints': candidates,
                        'type_collisions': collisions, 'baseline_donor_report': str(donor_report),
                        'sqrt_log': 'Inline composition of Real.tendsto_sqrt_atTop with prefixH_atTop. Log convergence at the variable clock T uses Real.tendsto_log_atTop; the existing prefix log limit is reused.'},
}
if phase == 'final':
    plan = read(out / 'affected-plan.json')
    affected = read(out / 'importers.json')['affected']
    assert set(plan['targets']) | set(affected) <= current.keys()
    checked = []
    for row in current.values():
        if not row['module'].startswith('D5.'):
            continue
        pin = Path('Golden/Frozen/state') / (row['source_path'] + '.json')
        if pin.is_file():
            assert read(pin) == state(row), pin
            checked.append(row['module'])
    assert owners.keys() | {module, clock} <= set(checked)
    verification['frozen_pins_verified'] = sorted(checked)
    verification['affected_importers'] = affected
    verification['report_targets'] = sorted(set(plan['targets']) | set(affected))

print(json.dumps(verification, indent=2, ensure_ascii=False, allow_nan=False))
