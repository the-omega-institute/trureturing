from contextlib import ExitStack
import fcntl,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path
local=len(sys.argv)>1
if local:
 d=Path(__file__).resolve().parent;r=d.parent;stage=d/('host-'+sys.argv[1]);stage.mkdir(exist_ok=True)
 subprocess.run(['node',r/'wait-dir-file.cjs',stage/'candidate.json'],check=True)
 c=json.loads((stage/'candidate.json').read_bytes());host=r/'cache-prepare-workspace/mac-host';out=stage/'mac'
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';c=json.loads(os.environ['BUILD_REVISIONS'])
out.mkdir(parents=True,exist_ok=True)
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),PYTHONDONTWRITEBYTECODE='1',MISE_ACTIVATE_AGGRESSIVE='1')
if local:
 for k,p in [('MISE_DATA_DIR','mise-data'),('MISE_CACHE_DIR','mise-cache'),('MISE_STATE_DIR','mise-state')]:env[k]=str(r/'frozen-retirement'/p)
 env['PATH']=str(r/'lean-workspace-runtime/aggregate-bin')+':'+env['PATH']
def git(*aa):return subprocess.check_output(['git',*aa],cwd=host,text=True).strip()
def park(st,p,b):
 if p.exists() or p.is_symlink():p.rename(b)
 def restore():
  if p.exists() or p.is_symlink():p.rename(b.with_name(b.name+'.generated'))
  if b.exists() or b.is_symlink():b.rename(p)
 st.callback(restore)
def cmd(*args):return subprocess.run(args,cwd=host,env=env,check=True)
cases=[('d5-positive','D5/S3/Arith/EuclidLemma.lean','true'),('d5-negative','D5/S1/Digit/Raw.lean','false'),('reg-positive','Reg/Support/DependentFamily.lean','true'),('reg-negative','Reg/Support/FieldLift.lean','false'),('removed','D5/OmegaHeaderRemoved.lean','false'),('marker','D5/OmegaHeaderControl.lean','false'),('malformed','D5/OmegaHeaderControl.lean','invalid Lean module header'),('missing-upstream','D5/OmegaHeaderControl.lean','missing imported Omega modules'),('removed-imported','D5/OmegaHeaderRemoved.lean','removed consumer inputs still imported')]
fixture={'marker':'module\npublic import OmegaChecks.InitCompiler.CompilerMarkers\n','malformed':'module\npublic import (\n','missing-upstream':'module\npublic import OmegaChecks.OmegaHeaderMissing\n','removed-imported':'module\npublic import D5.OmegaHeaderRemoved\n'}
rows=[]
def commands(mode,td):
 path=host/'D5/OmegaHeaderControl.lean';assert not path.exists()
 try:
  for label,file,expected in cases:
   if label in fixture:path.write_text(fixture[label])
   if label in ['d5-positive','d5-negative','reg-positive','reg-negative']:assert (host/file).is_file()
   manifest=td/'changed';manifest.write_bytes(os.fsencode(file)+b'\0')
   p=subprocess.run(['python3','-B','.github/scripts/omega-consumer.py','--host-impact','--changed',manifest],cwd=host,env=env,capture_output=True)
   (out/(mode+'-'+label+'.stdout')).write_bytes(p.stdout);(out/(mode+'-'+label+'.stderr')).write_bytes(p.stderr)
   expect_ok=expected in ('true','false')
   assert p.returncode==(0 if expect_ok else 1) and (p.stdout.decode().strip()==expected if expect_ok else expected in p.stderr.decode(errors='replace')),(mode,label,p.returncode,p.stdout[-300:],p.stderr[-900:])
   rows.append(dict(case=mode+'-'+label,exit=p.returncode,result=expected))
   if path.exists():path.unlink()
 finally:
  if path.exists():path.unlink()
def canonical(td):
 args=['mise','-C',str(host/'Meta/omega-host-headers'),'exec','http:trureturing-interface-inventory','--','trureturing-interface-inventory','--omega-host-headers',str(host)]
 p=subprocess.run(args,cwd=host,env=env,capture_output=True);assert p.returncode==0,p.stderr[-1000:]
 graph=json.loads(p.stdout);subjects=[s for _,s,_ in cases[:4]]
 assert all(n[:-5].replace('/','.') in graph for n in subjects)
 digest=hashlib.sha256(json.dumps(graph,sort_keys=True,separators=(',',':')).encode()).hexdigest()
 rows.append(dict(case='independent-graph',exit=0,modules=len(graph),edges=sum(map(len,graph.values())),sha256=digest))
with tempfile.TemporaryDirectory(dir=out.parent) as name,ExitStack() as restore:
 td=Path(name)
 if local:
  lock=restore.enter_context((host.parent/'make-host.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 old=git('rev-parse','HEAD');assert not git('status','--porcelain')
 git('switch','--quiet','--detach',c['base']);restore.callback(git,'switch','--quiet','--detach',old)
 for key in ['tools','build/tools-releases']:park(restore,host/key,td/Path(key).name)
 cmd('python3','-I','-B','.github/scripts/install-tools.py')
 cmd('lake','-d','Reg','env','true')
 stamp=host/'tools/.release-sha256';archive=host/'build/tools-releases';assert stamp.is_file() and list(archive.glob('*.tar.gz'))
 commands('original',td)
 git('switch','--quiet','--detach',c['head'])
 with ExitStack() as partial:
  park(partial,host/'tools/scripts/worktree/lean_artifact_inventory.py',td/'old-inventory.py')
  park(partial,host/'tools/lean-inspector-reg',td/'old-reg-inspector')
  park(partial,archive,td/'old-archives')
  commands('candidate',td)
  assert not list(archive.glob('*.tar.gz'))
 git('switch','--quiet','--detach',c['nopin'])
 with ExitStack() as clean:
  park(clean,host/'tools',td/'candidate-tools')
  park(clean,archive,td/'candidate-archives')
  canonical(td)
  assert not stamp.exists() and not list(archive.glob('*.tar.gz'))
 git('switch','--quiet','--detach',c['rollback']);commands('rollback',td)
 result=out/'results.json';tmp=result.with_suffix('.part');tmp.write_text(json.dumps(rows,indent=2)+'\n');tmp.replace(result)
 print(len(rows),'checked',flush=True)
