"""Read real historical pins through the fixed host's three deployed components."""
from pathlib import Path
import hashlib,json,os,subprocess
out=Path(os.environ['RUNNER_TEMP'])/'fixed-prefetch-controls'
out.mkdir()
root=Path.cwd()
refs=json.loads(os.environ['PREFETCH_CTRL'])
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==refs['candidate']
assert not Path('Meta/tools-release.json').exists() and not Path('tools').exists()
def run(*args):return subprocess.check_output(list(map(str,args)),text=True).strip()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def program(profile,tool,name):
    return run('mise','-q','-C','Meta/'+profile,'exec',tool,'--','/usr/bin/which',name)
checker=program('local-test-history','http:trureturing-ci-check','trureturing-ci-check')
scribe=program('ci-unit-definition','http:trureturing-scribe-lean-inputs','trureturing-scribe')
admission=program('current-admission','http:trureturing-admission','trureturing-admission')
known,unknown=refs['known'],refs['unknown']
pins={rev:json.loads(run('git','show',rev+':Meta/tools-release.json')) for rev in (known,unknown)}
cache=Path('build/tools-releases');cache.mkdir(parents=True,exist_ok=True)
rows={}
def save():
    t=out/'results.part'
    t.write_text(json.dumps(dict(rows=rows,pins=pins,host=refs['candidate'],platform=os.uname().sysname,arch=os.uname().machine),indent=2)+'\n')
    t.replace(out/'results.json')
def invoke(label,rev,argv,env=None):
    p=cache/(pins[rev]['sha256']+'.tar.gz')
    before=digest(p) if p.exists() else None
    ino=p.stat().st_ino if p.exists() else None
    result=subprocess.run(argv,env=os.environ|{'TRURETURING_ADMISSION':admission}|(env or {}),stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    (out/(label+'.out')).write_bytes(result.stdout);(out/(label+'.err')).write_bytes(result.stderr)
    r=dict(argv=list(map(str,argv)),exit=result.returncode,before=before,after=digest(p) if p.exists() else None,ino=ino,new_ino=p.stat().st_ino if p.exists() else None,markers=[l.removeprefix('CI_TEST_HISTORY ') for l in result.stdout.decode().splitlines() if l.startswith('CI_TEST_HISTORY ')])
    rows[label]=r;save();return r
runselect=lambda name,rev,env=None:invoke(name,rev,[checker,'prefetch-test-history',rev,scribe],env)
p=cache/(pins[known]['sha256']+'.tar.gz')
d=pins[known]['sha256']
unknown_d=pins[unknown]['sha256']
row=runselect('installed-inventories',known)
assert row['exit']==0 and row['markers']==['installed-inventories '+d] and row['after'] is None,row
row=runselect('unregistered',unknown)
assert row['exit']==0 and row['markers']==['fetch-archive '+unknown_d] and row['after']==unknown_d,row
row=invoke('prior-installer',known,['python3','-IB','.github/scripts/install-tools.py','--cache-revision',known])
assert row['exit']==0 and row['after']==d and not row['markers'],row
row=runselect('verified-cache',known)
assert row['exit']==0 and row['markers']==['cached-archive '+d] and row['ino']==row['new_ino'],row
p.write_bytes(b'existing damaged release bytes')
proxy='http://127.0.0.1:1'
env={k:proxy for k in ('HTTP_PROXY','HTTPS_PROXY','ALL_PROXY','http_proxy','https_proxy','all_proxy')}
env.update(NO_PROXY='',no_proxy='',MISE_OFFLINE='1')
row=runselect('download-failed',known,env)
assert row['exit'] and row['before']==row['after'] and row['ino']==row['new_ino'] and row['markers']==['fetch-archive '+d],row
bad=out/'wrong.tar.gz';bad.write_bytes(b'not this release')
row=invoke('checksum-failed',known,['python3','-IB','.github/scripts/install-tools.py','--cache-revision',known,'--archive',bad])
assert row['exit'] and row['before']==row['after'] and row['ino']==row['new_ino'] and 'SHA-256 mismatch' in (out/'checksum-failed.err').read_text(),row
row=runselect('restored-network',known)
assert row['exit']==0 and row['after']==d and row['ino']!=row['new_ino'] and row['markers']==['fetch-archive '+d],row
assert len(rows)==7 and not Path('tools/.release-sha256').exists()
