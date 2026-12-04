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
cases=[('d5','D5/S3/Arith/EuclidLemma.lean'),('reg','Reg/Support/DependentFamily.lean'),('empty','README.md'),('malformed','D5/OmegaPlanRowsMalformed.lean')]
rows=[]
def commands(mode,td):
    for label,file in cases:
        directory=td/(mode+'-'+label);directory.mkdir(); manifest=directory/'changed'
        manifest.write_bytes(os.fsencode(file)+b'\0'); ptr=host/file
        if label=='malformed':
            assert not ptr.exists();ptr.write_text('module\npublic import (\n')
        try:
            plan=directory/'plan.json';scope=directory/'scope.json';targets=directory/'targets.txt'
            p=subprocess.run(['python3','-B','.github/scripts/omega-consumer.py','--changed',manifest,'--write-scope',scope,'--cache-targets',targets,'--dag-plan',plan],cwd=host,env=env,capture_output=True)
        finally:
            if label=='malformed':ptr.unlink()
        (out/(mode+'-'+label+'.stdout')).write_bytes(p.stdout);(out/(mode+'-'+label+'.stderr')).write_bytes(p.stderr)
        expected=1 if label=='malformed' else 0
        assert p.returncode==expected,(mode,label,p.returncode,p.stdout[-350:],p.stderr[-1500:])
        row=dict(case=mode+'-'+label,exit=p.returncode)
        if expected:
            assert b'expected identifier' in p.stderr and not any(x.exists() for x in [plan,scope,targets]),p.stderr[-1500:]
        else:
            doc=json.loads(plan.read_bytes());units=doc['compiler_dag']['units'];row['units']=len(units)
            assert bool(units)==(label!='empty') and bool(doc['selected'])==(label!='empty')
            for key,unit in units.items():assert unit['fingerprint']==key and unit['members']==[unit['module']]
            row['plan']=hashlib.sha256(plan.read_bytes()).hexdigest();row['scope']=hashlib.sha256(scope.read_bytes()).hexdigest();row['targets']=hashlib.sha256(targets.read_bytes()).hexdigest()
            if mode!='original':
                before=td/('original-'+label)
                for x in [plan,scope,targets]:assert x.read_bytes()==(before/x.name).read_bytes(),(mode,label,x.name)
        rows.append(row);print(mode,label,row,flush=True)
with tempfile.TemporaryDirectory(dir=out.parent) as name,ExitStack() as restore:
 td=Path(name)
 if local:
  lock=restore.enter_context((host.parent/'make-host.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 old=git('rev-parse','HEAD');assert not git('status','--porcelain')
 git('switch','--quiet','--detach',c['base']);restore.callback(git,'switch','--quiet','--detach',old)
 for key in ['tools','build/tools-releases']:park(restore,host/key,td/Path(key).name)
 cmd('python3','-I','-B','.github/scripts/install-tools.py');cmd('lake','-d','Reg','env','true')
 config=host/'.config/mise/conf.d'
 env['TRURETURING_INTERFACE_INVENTORY']=subprocess.check_output(['mise','-C',config,'which','trureturing-interface-inventory','--tool','http:trureturing-interface-inventory'],cwd=host,env=env|dict(MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(config.parent)),text=True).strip()
 commands('original',td)
 git('switch','--quiet','--detach',c['head'])
 with ExitStack() as partial:
  park(partial,host/'tools/scripts/worktree/lean_module_dag.py',td/'old-dag.py')
  commands('candidate',td)
 git('switch','--quiet','--detach',c['rollback']);commands('rollback',td)
 result=out/'results.json';tmp=result.with_suffix('.part');tmp.write_text(json.dumps(rows,indent=2)+'\n');tmp.replace(result)
 print(len(rows),'checked',flush=True)
