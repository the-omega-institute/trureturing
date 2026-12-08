"""Run both public FILEMAP entry points on the same four genuine host revisions."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import tempfile

base=Path.cwd()
temp=Path(os.environ['RUNNER_TEMP'])
out=temp/'tower-evidence'
out.mkdir()
states=json.loads(os.environ['TOWER_STATES'])
kind=os.environ['TOWER_MODE']
report={}
for state,sha in states.items():
    with tempfile.TemporaryDirectory(dir=temp) as folder:
        host=Path(folder)/'host'
        subprocess.run(['git','worktree','add','--quiet','--detach',host,sha],check=True)
        try:
            pin=host/'Meta/tools-release.json'
            assert not (host/'tools').exists() and pin.exists()==state.startswith('historical')
            assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=host,text=True).strip()==sha
            assert not subprocess.check_output(['git','status','--porcelain'],cwd=host)
            env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=folder,MISE_ACTIVATE_AGGRESSIVE='1')
            rows={}
            for name,args in [('direct',['make','filemap-conform']),('registered',['make','ci-unit','UNIT=filemap'])]:
                result=subprocess.run(args,cwd=host,env=env,capture_output=True)
                (out/(state+'-'+name+'.stdout')).write_bytes(result.stdout)
                (out/(state+'-'+name+'.stderr')).write_bytes(result.stderr)
                findings=sorted({line.decode() for data in (result.stdout,result.stderr) for line in data.splitlines() if line.startswith(b'FILEMAP-')})
                assert state.startswith('historical') or not (host/'tools').exists()
                rows[name]={'exit':result.returncode,'findings':findings,'argv':args}
                print(state,name,result.returncode,len(findings),[line for line in findings if 'TOWER.yaml' in line],flush=True)
            report[state]={'sha':sha,'observations':rows}
            assert rows['direct']['exit']==rows['registered']['exit']
            assert rows['direct']['findings']==rows['registered']['findings']
            if state.startswith('historical'):
                assert rows['direct']['exit']==0 and not rows['direct']['findings']
            else:
                assert rows['direct']['exit']==2 and rows['direct']['findings']
        finally:
            subprocess.run(['git','worktree','remove','--force',host],check=True)
def findings(state):
    return set(report[state]['observations']['direct']['findings'])
before=findings('retired-before')
after=findings('retired-after')
difference=before-after
assert not after-before
assert len(difference) == (2 if kind=='retained' else 3)
assert all(' tools/TOWER.yaml:' in row for row in difference)
assert sum(row.startswith('FILEMAP-ACTOR-DANGLING ') for row in difference)==2
if kind=='retained':
    assert any(row.startswith('FILEMAP-PATTERN-EMPTY tools/TOWER.yaml:') for row in after)
else:
    assert not any(' tools/TOWER.yaml:' in row for row in after)
(out/'results.json').write_text(json.dumps(dict(states=states,mode=kind,runner=os.uname().sysname,arch=os.uname().machine,
                                              removed=sorted(difference),observations=report),indent=2)+'\n')
