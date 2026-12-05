"""Compare the public invocation on the same fully authenticated tools archive."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,tarfile
host=Path.cwd()
out=Path(os.environ['ADMISSION_RESULTS'])
out.mkdir(parents=True,exist_ok=True)
refs={k:os.environ['ADMISSION_'+k.upper()] for k in ('base','head','rollback')}
pin_name='Meta/tools-release.json'
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def digest(raw):return hashlib.sha256(raw).hexdigest()
assert git('diff','--name-only',refs['head'],refs['rollback'])=='Meta/current-admission/mise.toml'
pins={git('show',rev+':'+pin_name) for rev in refs.values()}
assert len(pins)==1
pin=json.loads(pins.pop())
scratch=Path(os.environ['RUNNER_TEMP'])
archive=scratch/'trureturing-tools.tar.gz'
subprocess.run(['gh','release','download',pin['version'],'-R','the-omega-institute/trureturing-tools','-p',archive.name,'-D',scratch],check=True)
assert digest(archive.read_bytes())==pin['sha256']
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1',SCRIBE_DOTNET=shutil.which('dotnet'))
for name in ('TRURETURING_ADMISSION','TRURETURING_SCRIBE_PROJECTION'):env.pop(name,None)
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--archive',str(archive)],env=env,check=True)
with tarfile.open(archive) as t:
 members=[e for e in t if e.isfile()]
 assert members and len({e.name for e in members})==len(members)
 for e in members:
  p=host/e.name
  assert e.name.startswith('tools/') and '..' not in Path(e.name).parts
  assert p.is_file() and not p.is_symlink() and p.read_bytes()==t.extractfile(e).read() and (p.stat().st_mode&0o111)==(e.mode&0o111),e.name
print('Verified original archive',pin['sha256'],len(members),'regular members',flush=True)
rows=[]
for k,target in [('base','test'),('head','test'),('rollback','test'),('base','gate'),('head','gate')]:
 name=k+'-'+target
 rev=refs[k]
 git('switch','--quiet','--detach',rev)
 assert not git('status','--porcelain') and json.loads((host/pin_name).read_bytes())==pin
 cmd=['make',target,'BASE='+rev]
 if target=='gate':cmd.append('PURPOSE=pull-request')
 result=subprocess.run(cmd,env=env,capture_output=True)
 (out/(name+'.stdout')).write_bytes(result.stdout)
 (out/(name+'.stderr')).write_bytes(result.stderr)
 lines=result.stdout.splitlines()
 plans=[x.decode() for x in lines if x.startswith(b'CI_PR_LEAN ')]
 objects=[json.loads(x) for x in lines if x.startswith(b'{"executed":')]
 checks=[json.loads(x[len(b'CI_CHECK '):]) for x in lines if x.startswith(b'CI_CHECK ')]
 selection=[json.loads(x[len(b'CI_LOCAL '):]) for x in lines if x.startswith(b'CI_LOCAL ')]
 comparable=dict(exit=result.returncode,plans=plans,rules=[v['executed'] for v in objects],diagnostics=[v['diagnostics'] for v in objects],checks=checks,selection=[{n:v[n] for n in ('hits','report','delta','source-delta','full-report','purpose')} for v in selection])
 rows.append(dict(case=name,revision=rev,comparison=comparable))
 (out/'partial.json').write_text(json.dumps(rows,indent=2)+'\n')
 print(name,'exit',result.returncode,'plans',plans,'rules',[len(x['executed']) for x in objects],'checks',[(x['check'],x['status']) for x in checks],flush=True)
 if target=='test':assert 'CI_PR_LEAN report_targets=0 program_targets=0' in plans,(name,result.stderr[-1300:])
 else:assert len(selection)==1 and checks,(name,result.stderr[-1300:])
 assert not git('status','--porcelain')
assert rows[0]['comparison']==rows[1]['comparison']==rows[2]['comparison'], 'historical Make test results differ'
assert rows[3]['comparison']==rows[4]['comparison'], 'historical gate results differ'
(out/'results.json').write_text(json.dumps(dict(refs=refs,rows=rows,archive=pin['sha256'],source=pin['source_sha'],archive_members=len(members)),indent=2)+'\n')
