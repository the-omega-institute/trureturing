from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess

root=Path.cwd()
tmp=Path(os.environ['RUNNER_TEMP'])
incoming=tmp/'incoming'
out=tmp/'consumer-results'
out.mkdir(exist_ok=True)
refs=json.loads(os.environ['RETIREMENT_REFS'])
call=lambda *args,**kw:subprocess.check_output(args,**kw)
assert call('git','rev-parse','HEAD',text=True).strip()==refs['retired']
assert call('git','rev-parse','HEAD^{tree}',text=True).strip()==refs['tree']
assert not call('git','status','--porcelain') and not (root/'tools').exists() and not (root/'Meta/tools-release.json').exists()
protected=refs['base']
pin=json.loads(call('git','show',protected+':Meta/tools-release.json'))
archive=root/'build/tools-releases'/(pin['sha256']+'.tar.gz')
assert pin['sha256']=='6b6e33a039e1e3bfd35a9003b2932cb3295c27254fd8851309d33158c3b146b0' and not archive.exists()
expected=json.loads(Path(__file__).with_name('archived-protected-report.json').read_bytes())
found=[f for f in incoming.rglob('scoped-lean-report.json') if sha256(f.read_bytes()).hexdigest()==expected['scoped-lean-report.json']]
assert found
report=found[0]
for candidate in found:
    if all((candidate.parent/name).is_file() and sha256((candidate.parent/name).read_bytes()).hexdigest()==h for name,h in expected.items()):
        report=candidate
        break
else:raise AssertionError('original signed report and sidecars unavailable')
reports=out/'reports'
reports.write_bytes(os.fsencode(report)+bytes([0]))
changed=out/'changed'
call('mise','-C','Meta/local-gate','exec','http:chrono-ci','--','/usr/bin/env','-C',str(root),'chrono-ci','worktree-paths',protected,changed)
paths=set(changed.read_bytes().split(bytes([0])))
assert b'Meta/tools-release.json' in paths and b'Meta/local-gate/mise.toml' in paths
env=os.environ.copy()
cmd=[env['TRURETURING_DELTA_ADMISSION'],'check-delta','--protected-base',protected,'--changed-paths-from',str(changed),'--scoped-reports-from',str(reports)]
evidence=dict(source=refs,changed_sha256=sha256(changed.read_bytes()).hexdigest(),pin=pin,report=expected,states={})
def save():
    (out/'archive-comparison.json').write_text(json.dumps(evidence,indent=2))
def run(label):
    result=subprocess.run(cmd,capture_output=True,env=env)
    for key,data in [('stdout',result.stdout),('stderr',result.stderr)]:
        (out/(label+'.'+key)).write_bytes(data)
    lines=(result.stdout+b'\n'+result.stderr).decode(errors='replace').splitlines()
    missing=[s for s in lines if s.startswith('INFRASTRUCTURE_FAILURE') and ('Could not find file' in s or 'Could not find a part of the path' in s) and str(archive) in s]
    stages=[]
    for line in lines:
        if line.startswith('{'):
            try: v=json.loads(line)
            except ValueError: continue
            if isinstance(v,dict) and v.get('event')=='gate_stage_timing': stages.append([v.get('stage'),v.get('status')])
    row=dict(exit=result.returncode,stdout=sha256(result.stdout).hexdigest(),stderr=sha256(result.stderr).hexdigest(),missing=missing,stages=stages,errors=[s[:900] for s in lines if 'INFRASTRUCTURE_FAILURE' in s or 'POLICY_FAILURE' in s])
    evidence['states'][label]=row
    save()
    return row
absent=run('absent')
assert absent['exit']!=0 and len(absent['missing'])==1
prep=subprocess.run(['python3','.github/scripts/install-tools.py','--cache-revision',protected],capture_output=True)
(out/'prepare.stdout').write_bytes(prep.stdout);(out/'prepare.stderr').write_bytes(prep.stderr)
evidence['prepare_exit']=prep.returncode;save()
assert prep.returncode==0
with archive.open('rb') as stream:
    import hashlib
    actual=hashlib.file_digest(stream,'sha256').hexdigest()
assert actual==pin['sha256'] and not (root/'tools').exists()
evidence['archive_bytes']=archive.stat().st_size
prepared=run('prepared')
held=tmp/archive.name
archive.rename(held)
try: withdraw=run('withdrawn')
finally: held.rename(archive)
restored=run('restored')
assert len(withdraw['missing'])==1 and withdraw['exit']==absent['exit'] and withdraw['stages']==absent['stages']
assert not prepared['missing'] and not restored['missing']
assert prepared['exit']==restored['exit'] and prepared['stages']==restored['stages']
assert not call('git','status','--porcelain') and not (root/'tools').exists()
evidence['end_clean']=True;save()
