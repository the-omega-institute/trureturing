"""Compare the actual planner across the pin deletion with and without its old archive."""
from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess
import tarfile


work=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'managed-build-results'
out.mkdir()
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()

retired=git('rev-parse','HEAD')
base=git('rev-parse','HEAD^')
assert retired==os.environ['HOST_RETIRED'] and base==os.environ['HOST_BASE']
pinpath='Meta/tools-release.json'
assert git('diff','--name-only',base,retired)==pinpath
pin=json.loads(git('show',base+':'+pinpath))
cache=work/'build/tools-releases'/(pin['sha256']+'.tar.gz')
assert not cache.exists() and not Path(pinpath).exists() and not Path('tools').exists()
env=os.environ.copy()
env['MISE_ACTIVATE_AGGRESSIVE']='1'
obs=dict(platform=platform.system(),retired=retired,base=base,pin=pin,rows={})

def save():
    (out/'results.json').write_text(json.dumps(obs,indent=2)+'\n')

def run(label,paths):
    manifest=out/(label+'.paths')
    manifest.write_bytes(b''.join(p.encode()+b'\0' for p in paths))
    command=['mise','-C','Meta/local-gate','exec','http:trureturing-scribe-lean-inputs','--',
             '/usr/bin/env','-C',str(work),'trureturing-scribe','lean-inputs','--affected',
             '--paths-from',str(manifest),'--base',base]
    result=subprocess.run(command,capture_output=True,env=env)
    (out/(label+'.stdout')).write_bytes(result.stdout)
    (out/(label+'.stderr')).write_bytes(result.stderr)
    # mise and the .NET SDK may print progress before the planner starts.
    stderr=[s for s in result.stderr.decode(errors='replace').splitlines() if s.strip()]
    row=dict(exit=result.returncode,input_count=len(paths),cache=cache.exists(),
             output_sha256=hashlib.sha256(result.stdout).hexdigest(),diagnostic=stderr[-1] if stderr else '')
    if result.returncode==0:
        parsed=json.loads(result.stdout)
        row['counts']={k:len(v) for k,v in parsed.items() if isinstance(v,list)}
    obs['rows'][label]=row
    assert not Path('tools').exists() and not Path(pinpath).exists()
    save()
    return row

negative=run('missing-history',[pinpath])
assert negative['exit'] and (pin['sha256']+'.tar.gz') in (out/'missing-history.stderr').read_text()
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',base],check=True)
assert hashlib.sha256(cache.read_bytes()).hexdigest()==pin['sha256']
with tarfile.open(cache) as tar:
    members=sorted(m.name for m in tar if m.isfile())
assert len(members)==len(set(members)) and members
toolrepo='repos/the-omega-institute/trureturing-tools'
def api(path):
    return json.loads(subprocess.check_output(['gh','api',toolrepo+path]))
source=api('/git/commits/'+pin['source_sha'])
top=api('/git/trees/'+source['tree']['sha'])['tree']
tree=next(i['sha'] for i in top if i['path']=='tools' and i['type']=='tree')
license=next(i for i in top if i['path']=='LICENSE')
published=api('/git/trees/'+tree+'?recursive=1')
assert not published['truncated'] and published['sha']==tree
expected={'tools/'+i['path']:i for i in published['tree'] if i['type']=='blob'}
expected['tools/LICENSE']=license
sources=sorted(expected)
assert sources==members
with tarfile.open(cache) as tar:
    for m in tar:
        if not m.isfile():
            continue
        b=tar.extractfile(m).read()
        entry=expected[m.name]
        assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==entry['sha'],m.name
        assert bool(m.mode & 0o111)==(entry['mode']=='100755'),m.name
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
lean='D5/S3/Arith/EuclidLemma.lean'
additional={'lock':[], 'with-lean':[lean],'with-blueprint':[blue]}
heads={'lock':retired}
for name,extra in additional.items():
    git('checkout','--quiet','--detach',retired)
    if extra:
        file=Path(extra[0])
        assert file.is_file()
        with file.open('ab') as f:
            f.write(b'\n')
        git('add','--',str(file))
        git('-c','user.name=Fixture','-c','user.email=fixture@users.noreply.github.com','commit','-qm','Exercise real planning path '+name)
        heads[name]=git('rev-parse','HEAD')
    changed=git('diff','--name-only',base,'HEAD').splitlines()
    assert set(changed)=={pinpath,*extra}
    run('archive-'+name,changed)
git('checkout','--quiet','--detach',retired)
obs['heads']=heads
obs['historical_member_count']=len(members)
obs['historical_names_sha256']=hashlib.sha256(b''.join(n.encode()+b'\0' for n in sources)).hexdigest()
cache.rename(out.parent/'saved-reference-tools.tar.gz')
for name,extra in additional.items():
    git('checkout','--quiet','--detach',heads[name])
    row=run('paths-'+name,[*sources,*extra])
    reference=obs['rows']['archive-'+name]
    assert row['exit']==reference['exit'] and row['output_sha256']==reference['output_sha256'],name
    if row['exit']:
        assert row['diagnostic']==reference['diagnostic'],(name,row,reference)
git('checkout','--quiet','--detach',retired)
mixed=run('independent-fourier',[blue])
assert mixed['exit']==0 and mixed['counts']['targets']>0
final=run('rollback',[pinpath])
assert final['exit']==negative['exit'] and (pin['sha256']+'.tar.gz') in (out/'rollback.stderr').read_text()
save()
assert all(obs['rows']['archive-'+name]['exit']==0 and obs['rows']['archive-'+name]['counts']['targets']>0 for name in additional)
