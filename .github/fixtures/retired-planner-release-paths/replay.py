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
assert len(members)==len(set(members))==1465
declared=Path('D5/S3/Arith/EuclidLemma.lean')
assert declared.is_file()
blueprint='Blueprint/'+str(declared.with_suffix('.scribe.cs'))
assert Path(blueprint).is_file()
additional={'lock':[], 'with-lean':[str(declared)],'with-blueprint':[blueprint]}
for name,extra in additional.items():
    run('archive-'+name,[pinpath,*extra])
# Check the publisher's tree independently of the archive before using names only.
tree='193ac8e149677bfce58b1018316892ebef32d15a'
published=json.loads(subprocess.check_output(['gh','api',f'repos/the-omega-institute/trureturing-tools/git/trees/{tree}?recursive=1']))
assert published['sha']==tree and not published['truncated']
sources=sorted(['tools/'+i['path'] for i in published['tree'] if i['type']=='blob']+['tools/LICENSE'])
assert sources==members
obs['historical_member_count']=len(members)
obs['historical_names_sha256']=hashlib.sha256(b''.join(n.encode()+b'\0' for n in sources)).hexdigest()
cache.rename(out.parent/'saved-reference-tools.tar.gz')
for name,extra in additional.items():
    row=run('paths-'+name,[*sources,*extra])
    reference=obs['rows']['archive-'+name]
    assert row['exit']==reference['exit'] and row['output_sha256']==reference['output_sha256'],name
    if row['exit']:
        assert row['diagnostic']==reference['diagnostic'],(name,row,reference)
final=run('rollback',[pinpath])
assert final['exit']==negative['exit'] and (pin['sha256']+'.tar.gz') in (out/'rollback.stderr').read_text()
save()
