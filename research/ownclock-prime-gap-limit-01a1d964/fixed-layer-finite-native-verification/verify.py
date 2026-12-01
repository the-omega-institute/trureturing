import hashlib
import json
from pathlib import Path
import sys

root = Path.cwd()
evidence = Path(__file__).parent
module = 'D5.S3.Arith.Robin.PriceRecord.FixedLayerFiniteActivation'
source = Path(module.replace('.', '/') + '.lean')
reg_source = Path('Reg') / source
theorems = {module + '.' + name for name in
            ('capped_minimum_isLeast', 'fixed_price_omitted_layers')}
expected_axioms = {'Classical.choice', 'Quot.sound', 'propext'}
report_path = evidence / 'fixed-layer.report.json'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

report = json.loads(report_path.read_text())
modules = {entry['module']: entry for entry in report['modules']}
owner, reg = modules[module], modules['Reg.' + module]
for entry, path in ((owner, source), (reg, reg_source)):
    assert entry['source_path'] == str(path)
    assert entry['source_sha256'].removeprefix('sha256:') == sha(path)
    assert not entry.get('information_registration_errors'), entry.get('information_registration_errors')
    for declaration in entry['declarations']:
        assert declaration['kind'] != 'axiom' and set(declaration['axioms']) <= expected_axioms, declaration
public = [d for d in owner['declarations'] if d['include_in_statement']
          and d['kind'] == 'theorem' and not d['name'].startswith('_private.')]
assert {d['name'] for d in public} == theorems, public

def find_registrations(data):
    if isinstance(data, dict):
        if data.get('key', {}).get('theorem') in theorems and 'state' in data:
            yield data
        for value in data.values():
            yield from find_registrations(value)
    elif isinstance(data, list):
        for value in data:
            yield from find_registrations(value)

registrations = list(find_registrations(reg.get('information_templates', {})))
assert len(registrations) == 2, registrations
assert {r['key']['theorem'] for r in registrations} == theorems, registrations
for r in registrations:
    assert r['state'] == 'declared_validated', r
    assert r['registration_source_path'] == str(reg_source), r
    assert r['bridge_kind'] == 'source-equivalence', r
    certificate = r['certificate']
    assert certificate['evidence_ref']
    binding = certificate['source_binding']
    assert binding['source_owner'] == module and binding['source_name'] == r['key']['theorem'], binding
    assert binding['coordinates'] == [] and len(binding['readouts']) == 1, binding
    assert binding['readouts'][0]['state_binder'] == 1, binding
    assert binding['telescope_size'] == (5 if r['key']['theorem'].endswith('isLeast') else 8), binding

scribe = Path('Blueprint') / source.with_suffix('.scribe.cs')
markdown = scribe.with_suffix('').with_suffix('.md')
artifact_paths = [source, reg_source, scribe, markdown]
rendered = markdown.read_text()
for fragment in ('capped_minimum_isLeast', 'fixed_price_omitted_layers',
                 '2 ≤ j ≤ K', 'K(p) ≥ m', 'Euler term'):
    assert fragment in rendered, fragment
state = None
if '--frozen' in sys.argv:
    state_path = Path('Golden/Frozen/state') / (str(source) + '.json')
    state = json.loads(state_path.read_text())
    expected = sorted((d['name_key'], d['kind']) for d in owner['declarations'] if d['include_in_statement'])
    actual = sorted((d['declaration_name_key'], d['kind']) for d in state['declarations'])
    assert actual == expected, state
    artifact_paths.append(state_path)
print(json.dumps(dict(
    scope={'modules': len(modules), 'report_sha256': sha(report_path)},
    theorems=public, registrations=registrations, freeze_state=state,
    source_sha256={str(path): sha(path) for path in artifact_paths},
), ensure_ascii=False, indent=2, allow_nan=False))
