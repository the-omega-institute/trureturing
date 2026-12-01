import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

out = Path(__file__).resolve().parent
module = 'D5.S3.Arith.Robin.PriceRecord.FixedPriceMinimizerClock'
reg_module = 'Reg.' + module
d5 = Path(module.replace('.', '/') + '.lean')
reg = Path('Reg') / d5
scribe = (Path('Blueprint') / d5).with_suffix('.scribe.cs')
projection = (Path('Blueprint') / d5).with_suffix('.md')
pin = Path('Golden/Frozen/state') / (str(d5) + '.json')
report = out / 'affected.report.json'
draft = out.parent / 'tangent-clock-source/FixedPriceMinimizerClock.lean'
names = ('fixed_price_minimizer_clock_eventually_between', 'fixed_price_minimizer_clock_tendsto')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def head(command):
    return subprocess.check_output(['git', *command], text=True).strip()

def decl_source(text, kind, name, end):
    match = re.search(r'^' + kind + ' ' + name + r' .*?' + end, text, re.M | re.S)
    assert match, name
    return match[0]

def registration_rows(obj):
    if isinstance(obj, dict):
        if obj.get('key', {}).get('theorem') in {module + '.' + n for n in names} and 'state' in obj:
            yield obj
        for child in obj.values():
            yield from registration_rows(child)
    elif isinstance(obj, list):
        for child in obj:
            yield from registration_rows(child)

def main():
    assert head(['rev-parse', '--path-format=absolute', '--git-common-dir']) == '/Users/macstudio/omega/trureturing/.git'
    assert sha(draft) == '6e2187ff1c40db8fc8e02155a8192af439f6be6c03a4b9fa405acfc5c8d8974f'
    source = d5.read_text()
    original = draft.read_text()
    statements = {name: decl_source(source, 'theorem', name, r' := by$') for name in names}
    for name, statement in statements.items():
        assert statement == decl_source(original, 'theorem', name, r' := by$'), name
    assert decl_source(source, 'def', 'IsMinimizer', '\n\n') == decl_source(original, 'def', 'IsMinimizer', '\n\n')
    assert not re.search(r'\b(sorry|admit|axiom)\b', source), d5
    modules = {item['module']: item for item in json.loads(report.read_bytes())['modules']}
    selected = {}
    for name, file in ((module, d5), (reg_module, reg)):
        selected[name] = modules[name]
        assert selected[name]['source_sha256'] == 'sha256:' + sha(file), file
        assert selected[name]['source_path'] == str(file), file
        assert not selected[name].get('information_registration_errors'), selected[name].get('information_registration_errors')
        for decl in selected[name]['declarations']:
            assert decl['kind'] != 'axiom' and set(decl['axioms']) <= allowed, decl
    public = {row['name']: row for row in selected[module]['declarations']
              if row['kind'] == 'theorem' and row['include_in_statement'] and row['name'].startswith(module + '.')}
    assert set(public) == {module + '.' + name for name in names}, public
    bindings = list(registration_rows(selected[reg_module].get('information_templates', {})))
    validated = {row['key']['theorem'] for row in bindings if row['state'] == 'declared_validated'
                 and row.get('bridge_kind') == 'source-equivalence'
                 and row.get('certificate', {}).get('source_binding', {}).get('source_name') == row['key']['theorem']}
    checks = {file.stem: int(file.read_text()) for file in sorted((out / 'logs').glob('*.exit'))}
    files = [p for p in (d5, reg, scribe, projection, pin) if p.is_file()]
    result = {
        'head': head(['rev-parse', 'HEAD']),
        'worktree': str(Path.cwd()),
        'draft_sha256': sha(draft),
        'source_sha256': {str(p): sha(p) for p in files},
        'report': {'path': str(report), 'sha256': sha(report), 'targets': [module, reg_module]},
        'theorems': {module + '.' + n: public[module + '.' + n] | {'source_statement': statements[n]}
                     for n in names},
        'registrations': bindings,
        'test_exits': checks,
    }
    if pin.is_file():
        frozen = json.loads(pin.read_bytes())
        expected = {row['name_key'] for row in public.values()}
        assert expected <= {row['declaration_name_key'] for row in frozen['declarations']}, pin
        result['freeze_state'] = {'path': str(pin), 'sha256': sha(pin), 'statement_id': frozen['statement_id']}
    print(json.dumps(result, ensure_ascii=False, indent=2))
    assert validated == set(public), (validated, [(b['state'], b.get('diagnostic')) for b in bindings])

if __name__ == '__main__':
    main()
