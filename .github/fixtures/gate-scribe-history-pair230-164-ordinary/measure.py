"""Exercise the installed gate planner on its ordinary changed paths and published base."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tomllib

refs=json.loads(os.environ['GATE_READERS'])
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'gate-reader-evidence'
out.mkdir()
base=refs['base']
def cmd(*a,**kw):
    return subprocess.check_output(list(map(str,a)),**kw)
def git(*a):
    return cmd('git',*a).decode().strip()
assert git('rev-parse','HEAD')==refs['retired'] and git('rev-parse','origin/dev')==base
assert not git('status','--porcelain') and not Path('tools').exists() and not Path('Meta/tools-release.json').exists()
pin=json.loads(git('show',base+':Meta/tools-release.json'))
cache=root/'build/tools-releases'/(pin['sha256']+'.tar.gz')
assert not cache.exists()
changes=out/'changed'
cmd('mise','-C','Meta/local-ci-paths','exec','http:chrono-ci','--','/usr/bin/env','-C',root,'chrono-ci','worktree-paths',base,changes)
plan=cmd('make','gate-plan')
(out/'gate-plan.log').write_bytes(plan)
row,=[json.loads(line[9:]) for line in plan.splitlines() if line.startswith(b'CI_LOCAL ')]
assert row['base']==base and row['candidate']==git('write-tree') and row['hits']['current']
cfg='Meta/local-gate/mise.toml'
old=out/'prior';old.mkdir()
previous=refs.get('scribe_previous',base)
if previous!=base:cmd('git','fetch','--depth=1','--no-tags','--no-write-fetch-head','origin',previous)
(old/'mise.toml').write_bytes(cmd('git','show',previous+':'+cfg))
new_cfg=tomllib.loads(Path(cfg).read_text())
old_cfg=tomllib.loads((old/'mise.toml').read_text())
tool='http:trureturing-scribe-lean-inputs'
s1,s2=old_cfg['tools'].pop(tool),new_cfg['tools'].pop(tool)
assert old_cfg==new_cfg and s1['version']==refs['previous_version'] and s2['version']==refs['version']
assert s1['version']!=s2['version'] and '# Source '+refs['source']+'\n[tools."'+tool+'"]' in Path(cfg).read_text()
rows={}
def measure(label,profile):
    dest=out/(label+'.json')
    exe=['mise','-C',str(profile),'exec','http:trureturing-ci-check',tool,'--','/usr/bin/env','-C',str(root),'trureturing-ci-check','write-lean-plan',str(changes),str(dest)]
    cp=subprocess.run(exe,env=os.environ|{'CI_BASE':base,'MISE_TRUSTED_CONFIG_PATHS':str(old)+os.pathsep+str(root),'MISE_ACTIVATE_AGGRESSIVE':'1'},capture_output=True)
    (out/(label+'.err')).write_bytes(cp.stderr)
    (out/(label+'.out')).write_bytes(cp.stdout)
    rows[label]={'exit':cp.returncode,'archive':hashlib.sha256(cache.read_bytes()).hexdigest() if cache.is_file() else None,'plan':hashlib.sha256(dest.read_bytes()).hexdigest() if dest.is_file() else None,'stderr':cp.stderr.decode(errors='replace').splitlines()[-4:]}
    (out/'results.json').write_text(json.dumps(dict(rows=rows,refs=refs,platform=os.uname().sysname,arch=os.uname().machine,changed_sha256=hashlib.sha256(changes.read_bytes()).hexdigest(),gate=row),indent=2)+'\n')
    return rows[label]
before=measure('previous',old)
updated=measure('candidate',root/'Meta/local-gate')
back=measure('rollback',old)
restored=measure('restored',root/'Meta/local-gate')
assert not cache.exists()
cache.parent.mkdir(parents=True,exist_ok=True)
cmd('gh','release','download',pin['version'],'--repo','the-omega-institute/trureturing-tools','--pattern','trureturing-tools.tar.gz','--output',cache)
assert hashlib.sha256(cache.read_bytes()).hexdigest()==pin['sha256']
control=measure('historical',old)
assert before['exit']==back['exit']==2 and all(pin['sha256'] in '\n'.join(r['stderr']) for r in (before,back))
assert updated['exit']==restored['exit']==control['exit']==0 and updated['plan']==restored['plan']==control['plan']
assert not updated['archive'] and not restored['archive'] and control['archive']==pin['sha256']
