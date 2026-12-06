"""Compare the original report keys with the published reader's keys on this historical tree."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

binary, workspace, target, index_path = map(Path,sys.argv[1:])
issuer, = [d for d in (binary.parent.parent/'lib/lake-seed').iterdir() if (d/'tools/scripts/worktree/lean_module_cache.py').is_file()]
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
count=sum(index[n]['key']==targets[n]['key'] for n in index)
first=sorted(index)[0]
print(json.dumps(dict(matched=count,total=len(index),sample_module=first,original=index[first],recomputed=targets[first],
    environment=cache.compiler_environment(target),available_inputs=len(active),reported=len(reported),map_sample=reported[first])))
