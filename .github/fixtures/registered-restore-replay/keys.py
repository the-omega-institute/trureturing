"""Compare the original report keys with the published reader's keys on this historical tree."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

binary, workspace, target, index_path, provenance_file = map(Path,sys.argv[1:])
issuer = binary.parent.parent/'lib/lake-seed/3965a19507e1736dfd1a6239cd9b0d0b4c12df32'
assert (issuer/'tools/scripts/worktree/lean_module_cache.py').is_file()
manifest=(workspace.parent/'runtime-files.txt').read_text().splitlines()
independent=(target/'.config/mise/conf.d/reg-interface.toml').is_file()
active = {}
for item in manifest:
    first=item.split('/')[:2]
    if len(first)!=2 or first[0]!='tools' or first[1] not in (['lean-inspector','lean-inspector-reg']+([] if independent else ['lean-inspector-interface'])):
        continue
    installed=target/item
    source=workspace.parent/item
    if installed.is_file(): assert hashlib.sha256(installed.read_bytes()).digest()==hashlib.sha256(source.read_bytes()).digest()
    active[item]=str(installed if installed.is_file() else source)
os.environ['COMPILER_CACHE_INSPECTOR_INPUTS']=json.dumps(active)
os.environ['COMPILER_CACHE_UTILITY_READER']=str(workspace.parent/'managed/StrataLint.Lean.dll')
sys.path.insert(0,str(issuer/'tools/scripts/worktree'))
import lean_module_cache as cache
index=json.loads(index_path.read_bytes())['targets']
reported=json.loads(subprocess.check_output([workspace,'--host-root',target,'validate-inputs','--modules-json']))
modules, targets=cache.checkout_targets(target,kind='report',requested=list(index),report_modules=reported)
mismatches={n:dict(old=index[n],new=targets[n],reported=reported[n]) for n in index if index[n]['key']!=targets[n]['key']}
provenance=json.loads(provenance_file.read_bytes())
logical=provenance['files']
binding=cache.inventory.interface_binding(target)
differences={}
for name,original in logical.items():
    present=cache.inventory.workspace_input(target,Path(name))
    if not present.is_file():
        digest=None
    else:
        digest=hashlib.sha256(present.read_bytes()).hexdigest()
    if digest!=original:
        differences[name]=dict(expected=original,observed=digest,effective=str(present))
record=dict(matched=len(index)-len(mismatches),mismatches=mismatches,environment=cache.compiler_environment(target),
            independent=independent,binding=binding,active_materials=active,missing_inputs=differences,
            utility_originals=provenance['utilities'])
print(json.dumps(record,sort_keys=True))
