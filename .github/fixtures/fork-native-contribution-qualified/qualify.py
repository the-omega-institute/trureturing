"""Run the documented old and released contribution checks in the same linked worktree."""
import hashlib,json,os,platform,runpy,shlex,shutil,subprocess,sys,tomllib
from pathlib import Path
here=Path(__file__).resolve().parent;helpers=runpy.run_path(str(here/'reference.py'));prv=runpy.run_path(str(here/'provenance.py'))
plan=json.loads((here/'plan.json').read_bytes());kind=os.environ['FORK_HOST_KIND'];case=plan['hosts'][kind]
temp=Path(os.environ['RUNNER_TEMP']);host=temp/'native-fork-check';out=temp/'fork-audit-results';out.mkdir()
git=helpers['git'];stage=Path.cwd()
subprocess.run(['git','worktree','add','--detach',host,case['outer']],check=True)
if (stage/'.lake').exists():shutil.move(stage/'.lake',host/'.lake')
os.chdir(host);os.environ.update(MISE_TRUSTED_CONFIG_PATHS=os.pathsep.join([str(stage),str(host)]),LAKE_CACHE_DIR=str(host/'.lake/ci-artifact-cache'))
helpers['trace_dotnet'](out);pin=Path(plan['pin']);audit=Path('Meta/fork-audit/mise.toml');lock=Path('Meta/tools-release.json');skill=Path('skills/lean-fork-contribute/SKILL.md')
old='tools/scripts/lean-fork-contribute/scripts/check.py';native=shlex.split(plan['command']);family,arch,_=helpers['PLATFORMS'][platform.system(),platform.machine()]
def jsonfile(name,data): (out/(name+'.json')).write_text(json.dumps(data,indent=2)+'\n')
def execute(name,args,code,diagnostic):
 trace=out/(name+'.trace');log=out/(name+'.log');env=os.environ|dict(FORK_TRACE=str(trace),FORK_CAPTURE='')
 with log.open('wb') as stream:result=subprocess.run(args,env=env,stdout=stream,stderr=subprocess.STDOUT)
 tail=log.read_bytes();assert result.returncode==code and diagnostic.encode() in tail,(name,result.returncode,tail[-3000:])
 return trace.read_text() if trace.is_file() else ''
def require_clean_tools():
 archives={p.name:helpers['digest'](p) for p in Path('build/tools-releases').glob('*.tar.gz')}
 assert not Path('tools/.release-sha256').exists() and not lock.exists()
 owners=prv['attribution'](Path('tools'),archives)
 pending=owners['unattributed_files']
 if pending:
  snapshot=out/'generated-lake';snapshot.mkdir(exist_ok=True)
  for name in pending:
   source=Path(name)
   if source.is_file() and not source.is_symlink():
    capture=snapshot/source;capture.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(source,capture)
  jsonfile('archive-material',owners)
  loader=runpy.run_path(str(here/'lake_outputs.py'))
  try:
   generated=loader['qualify'](host,owners,out)
   assert set(pending)==set(generated)
   owners['verified_generated']=generated;owners['unattributed_files']=[]
  except Exception as error:
   owners['generated_verification_error']=repr(error)
 assert not owners['unattributed_links'] and archives.keys()==owners['component_archives'].keys(),owners
 return {'archive':archives,'attribution':owners}
rows={}
for role,key in [('standalone','outer'),('candidate','candidate'),('historical','previous'),('restored','candidate')]:
 revision=case[key];git('switch','--quiet','--detach',revision);assert not helpers['status']()
 args=(native if role!='historical' else [sys.executable,old])+['--repository',str(host),'--base',revision,'--module',helpers['ARENA']]
 doc=skill.read_text()
 if role=='historical':
  assert 'python3 '+old+' ' in doc;subprocess.run(['make','install-tools'],check=True)
 else:
  assert plan['command']+' ' in doc
  conf=tomllib.loads(pin.read_text())['tools']['http:trureturing-fork-scope'];assert conf['platforms'][family]['checksum']=='sha256:'+plan['runner']['files']['trureturing-fork-scope-'+arch]
  helpers['package'](plan['audit'])
 outer=role=='standalone'
 if outer:before=require_clean_tools()
 if role in ('historical','candidate','restored'):
  prefix=args[:args.index('--repository')]
  execute(role+'-help',prefix+['--help'],0,'--base')
  execute(role+'-missing-base',prefix,2,'--base')
  if role=='restored':
   args=prefix+[f'--repository={host}',f'--base={revision}',f'--module={helpers["ARENA"]}']
 trace=execute(role,args,0,'FORK_CHECK_OK')
 assert '\tfork-frozen-inputs\t' in trace
 if role!='historical':assert '\tfork-audit\t' in trace
 report=Path('.lake/build/stratalint/scoped-lean-report.json')
 row=dict(head=revision,args=args,exit=0,report=helpers['digest'](report),materials=helpers['digest'](report.with_suffix('.json.materials.zip')),audit='\tfork-audit\t' in trace)
 if role!='standalone':row['cli']={'help':0,'missing-base':2,'equals':role=='restored'}
 if outer:
  row['before']=before;row['after']=require_clean_tools()
  assert not prv['AGGREGATE_LOG'].search((out/(role+'.log')).read_bytes())
 if role=='candidate':
  content=audit.read_bytes()
  try:
   audit.unlink()
   execute('missing-audit',args,1,'missing required fork audit pin')
  finally:audit.write_bytes(content)
  content=pin.read_bytes()
  try:
   pin.write_bytes((here/'old-runner.toml').read_bytes())
   execute('old-runner',args,1,'expected the resolved protected base commit')
  finally:pin.write_bytes(content)
  row['controls']={'missing-audit':1,'old-runner':1}
 delta=git('diff','--name-only','HEAD').splitlines()
 assert not set(delta)-{str(helpers['MARKDOWN'])},delta
 if delta:git('restore','--',*delta)
 rows[role]=row;jsonfile(role,row)
assert len({row['report'] for row in rows.values()})==1
jsonfile('results',dict(kind=kind,platform=platform.system(),machine=platform.machine(),case=case,rows=rows))

assert not rows['standalone']['after']['attribution']['unattributed_files'],rows['standalone']['after']['attribution'].get('generated_verification_error')
