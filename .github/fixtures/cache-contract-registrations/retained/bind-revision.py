import json,subprocess
from pathlib import Path
p=Path(__file__).parent/'selftest'
s=json.loads((p/'registration-original.json').read_bytes())
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
assert git('rev-parse','HEAD^{tree}')==s['selected_tree']
s['selftest']['retired']=git('rev-parse','HEAD')
(p/'registration.json').write_text(json.dumps(s))
