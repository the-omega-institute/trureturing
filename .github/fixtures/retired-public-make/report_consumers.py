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
evidence=dict(snapshots={},operations={},source=refs,changed_sha256=sha256(changed.read_bytes()).hexdigest(),pin=pin,report=expected,states={})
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

import hashlib
import tarfile
def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream,'sha256').hexdigest()

def snapshot(label):
    tools=root/'tools'
    local={}
    if tools.is_dir():
        for entry in sorted(tools.rglob('*')):
            name=str(entry.relative_to(tools))
            if entry.is_symlink():local[name]='symlink:'+os.readlink(entry)
            elif entry.is_file():local[name]=digest(entry)
    snapshots=evidence['snapshots']
    snapshots[label]=dict(status=call('git','status','--porcelain=v1','--untracked-files=normal',text=True).splitlines(),
        tools=tools.exists(),files=local,archive=archive.exists())
    save()

def operate(label,command):
    result=subprocess.run(command,capture_output=True,env=env)
    row={'command':command,'exit':result.returncode}
    for stream in ['stdout','stderr']:
        raw=getattr(result,stream)
        (out/(label+'.'+stream)).write_bytes(raw)
        row[stream]=sha256(raw).hexdigest()
        row[stream+'_tail']=raw.decode(errors='replace').splitlines()[-10:]
    evidence['operations'][label]=row
    save()
    return row

snapshot('initial')
prep=operate('prepare',['python3','.github/scripts/install-tools.py','--cache-revision',protected])
assert prep['exit']==0 and digest(archive)==pin['sha256']
with tarfile.open(archive,'r:gz') as tf:
    members={m.name:hashlib.file_digest(tf.extractfile(m),'sha256').hexdigest() for m in tf if m.isfile()}
(out/'archive-members.json').write_text(json.dumps(members,sort_keys=True))
evidence['archive_members']=dict(count=len(members),sha256=digest(out/'archive-members.json'))
snapshot('cached')
before=run('before-lake')
snapshot('before-lake')
omega='omegamath'
root_manifest=root/'lake-manifest.json'
reg_manifest=root/'Reg/lake-manifest.json'
scripts=[root_manifest,reg_manifest]
fingerprints={str(p.relative_to(root)):digest(p) for p in scripts}
def deps(p):return {r['name']:r for r in json.loads(p.read_bytes())['packages'] if r['type']=='git'}
want=deps(reg_manifest)
pin_omega=want[omega]
assert deps(root_manifest)[omega]['rev']==pin_omega['rev']=='c64650600c048fead65474535c97ea3586d63c28'
assert pin_omega['url']==deps(root_manifest)[omega]['url']
assert 'Missing pinned Git dependency '+omega+' at '+pin_omega['rev'] in (out/'before-lake.stderr').read_text(errors='replace')
# Lake resolves this checkout's existing Reg manifest when computing its environment.
lake=operate('lake-env',['lake','-d','Reg','env','lean','--version'])
snapshot('after-lake')
checkouts={}
pkg=root/'Reg'/json.loads(reg_manifest.read_bytes())['packagesDir']
for name,row in want.items():
    path=pkg/name
    if not (path/'.git').exists():continue
    checkouts[name]=dict(sha=call('git','-C',str(path),'rev-parse','HEAD',text=True).strip(),expected=row['rev'],url=call('git','-C',str(path),'remote','get-url','origin',text=True).strip())
evidence['dependency_checkouts']=checkouts
evidence['manifests']={str(p.relative_to(root)):{'before':fingerprints[str(p.relative_to(root))],'after':digest(p)} for p in scripts}
save()
assert lake['exit']==0 and checkouts[omega]['sha']==pin_omega['rev'] and all(r['before']==r['after'] for r in evidence['manifests'].values())
assert all(r['sha']==r['expected'] for r in checkouts.values())
after=run('after-lake')
snapshot('after-delta')
assert 'Missing pinned Git dependency '+omega+' at '+pin_omega['rev'] not in (out/'after-lake.stderr').read_text(errors='replace')
for label,row in evidence['snapshots'].items():
    row['archive_matches']={local:[name for name,h in members.items() if h==fingerprint] for local,fingerprint in row['files'].items()}
save()
