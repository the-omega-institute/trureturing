"""Execute the protected dependency and project handoff steps against a real compiled sentinel."""
from pathlib import Path
import concurrent.futures, hashlib, json, os, platform, shutil, subprocess, sys, textwrap
host, clean, baseline, stage=[Path(v).resolve() for v in sys.argv[1:]];stage.mkdir(parents=True,exist_ok=True)
action=Path('.github/actions/lean-cache-release-seed/action.yml')
pin=Path('Meta/publication-project-handoff/mise.toml');dep_pin=Path('Meta/publication-dependency-cache/mise.toml')
def step(body,title):
 lines=body.splitlines();start=lines.index('    - name: '+title);begin=lines.index('      run: |',start)+1
 end=next((i for i in range(begin,len(lines)) if lines[i].strip() and not lines[i].startswith('        ')),len(lines))
 return textwrap.dedent('\n'.join(lines[begin:end]))+'\n'
old=step(baseline.read_text(),'Validate and install the selected seeds');new=step((host/action).read_text(),'Validate and install the selected seeds')
early=step((host/action).read_text(),'Validate and install the dependency seed');assert early==step(baseline.read_text(),'Validate and install the dependency seed')
assert 'python3 tools/scripts/worktree/lean_actions.py' in old and 'release-handoff' in new
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode())
def run(args,**kw):return subprocess.run(args,check=True,**kw)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def tree(root):
 return {f.relative_to(root).as_posix():digest(f) for f in root.rglob('*') if f.is_file()}
def persist(p,v):write(p,json.dumps(v,indent=2)+'\n')
rev='bc'*20;arch={'aarch64':'arm64','x86_64':'x64'}.get(platform.machine(),platform.machine());part=platform.system().lower()+'-'+arch
project='lean-project-push-'+rev+'-'+part+'-';dep='lean-dependency-v4-'+rev+'-'+part+'-'
sentinel=Path('.lake/build/lib/lean/D5/S0/Tower/GoldenGapWord.olean')
compiled=stage/'compiled';compiled.mkdir(exist_ok=True);(compiled/'lean-toolchain').write_bytes((host/'lean-toolchain').read_bytes())
write(compiled/'GoldenGapWord.lean','def goldenGapWord : Nat := 42\n')
run(['lean','-o','GoldenGapWord.olean','GoldenGapWord.lean'],cwd=compiled);olean=(compiled/'GoldenGapWord.olean').read_bytes()
assert len(olean)>100
cases={'cold':('none','0','false','0'),'warm':('legacy','0','false','0'),'wrong-partition':('auto','0','false','0'),'missing-directory':('auto','0','false','0'),'partial':('partial','2','false','0'),'missing-sentinel':('partial','2','false','0'),'complete':('complete','2','true','0'),'incomplete':('complete','2','false','0'),'resumed':('partial','0','false','1'),'bad-resume':('release','0','false','1'),'unknown':('different','0','false','0'),'noncanonical-count':('complete','01','true','0'),'parallel':('parallel','0','false','0'),'unexpected-build':('release','0','false','0'),'adopted':('legacy','0','false','0'),'shard-no-manifest':('complete','3','true','0'),'invalid-project':('legacy','0','false','0')}
def exercise(pair):
 name,(mode,available,complete,resumed)=pair;arms=[]
 for arm in ('old','candidate','rollback'):
  case=stage/name/arm;root=case/'root';root.mkdir(parents=True);envout=case/'github-env';write(envout,'previous=1\n')
  manifest=root/'lake-manifest.json';write(manifest,json.dumps({'packages':[{'name':'mathlib','rev':rev}]}))
  # Read the actual dependency step before arranging the independently downloaded project layer.
  for pin_path in (pin,dep_pin):
   source=host/pin_path
   (root/pin_path).parent.mkdir(parents=True,exist_ok=True);shutil.copy2(source,root/pin_path)
  if arm!='candidate':(root/'tools').symlink_to(host/'tools',target_is_directory=True)
  write(root/'.lake/packages/mathlib/prepared.bin',b'dependency which was restored by the predecessor')
  env=os.environ|dict(GH_TOKEN='',GITHUB_TOKEN='',GITHUB_RUN_ID='14',GITHUB_RUN_ATTEMPT='3',GITHUB_REF='refs/heads/dev',
    GITHUB_SHA='ab'*20,STRATALINT_CACHE_CHECKED_OUT_SHA='ab'*20,GITHUB_WORKSPACE=str(root),GITHUB_ENV=str(envout),
    MISE_TRUSTED_CONFIG_PATHS=str(root)+os.pathsep+str(host),MISE_CEILING_PATHS=str(root/'Meta'),PYTHONDONTWRITEBYTECODE='1',
    DEPENDENCY_KEY=dep+'9-2',DEPENDENCY_OUTCOME='success',PROJECT_KEY=project+'7-2',PROJECT_OUTCOME='success',
    HANDOFF=mode,AVAILABLE=available,COMPLETE=complete,RESUMED=resumed)
  write(root/'.lake/packages/.stratalint-actions-inputs.json',json.dumps({'inputs_sha256':hashlib.sha256(b'cached dependency inputs').hexdigest()}))
  early_process=run([os.environ.get('HANDOFF_SHELL','bash'),'-e','-o','pipefail','-c',early],cwd=root,env=env,capture_output=True,text=True)
  (case/'dependency.stdout').write_text(early_process.stdout)
  record=root/'build/lean-cache/dependency-restored.json';prior_record=record.read_bytes();prior_packages=tree(root/'.lake/packages')
  assert len(prior_record)>10 and 'restored' in early_process.stdout
  if name not in ('cold','missing-directory','missing-sentinel','parallel','incomplete','noncanonical-count'):write(root/sentinel,olean)
  if name in ('warm','wrong-partition','adopted'):
   write(root/'.lake/build/stratalint/raw-lean-report.json.old','retired')
   write(root/'.lake/build/lean-inspector/inputs.json','retired')
  if name in ('cold','parallel'):env['PROJECT_OUTCOME']='skipped';env['PROJECT_KEY']=''
  if name=='wrong-partition':env['PROJECT_KEY']='unrelated'
  if name=='invalid-project':env['PROJECT_OUTCOME']='invalid'
  if name=='adopted':write(root/'build/lean-cache/pr-adopted.json',json.dumps(dict(repository=str(root),checkout='ab'*20,run='14',attempt='3',ref='refs/heads/dev',artifact=1,merged=True)))
  if name=='shard-no-manifest':manifest.unlink()
  proc=subprocess.run([os.environ.get('HANDOFF_SHELL','bash'),'-e','-o','pipefail','-c',new if arm=='candidate' else old],cwd=root,env=env,capture_output=True,text=True)
  (case/'stdout').write_text(proc.stdout);(case/'stderr').write_text(proc.stderr)
  assert tree(root/'.lake/packages')==prior_packages and record.read_bytes()==prior_record,(name,arm,'changed dependencies')
  if arm=='candidate':assert not (root/'tools').exists()
  result=dict(exit=proc.returncode,stdout=proc.stdout,stderr=proc.stderr,env=envout.read_text(),build=tree(root/'.lake/build'))
  persist(case/'observation.json',result);arms.append(result)
 if name=='invalid-project':
  for arm,output in zip(('old','candidate','rollback'),arms):
   assert output['exit']==2 and (('invalid Actions project restore outcome' in output['stderr']) if arm=='candidate' else ('--project-outcome: invalid choice:' in output['stderr'])),(arm,output)
  arms=[dict(output,stderr='invalid project outcome') for output in arms]
 assert arms[0]==arms[1]==arms[2],(name,[(k,[v[k] for v in arms]) for k in arms[0] if arms[0][k]!=arms[1][k]])
 row=arms[0]
 if name=='warm':assert row['exit']==0 and list(row['build'].values())==[hashlib.sha256(olean).hexdigest()] and 'SEEDED=1' in row['env']
 return dict(case=name,exit=row['exit'],bytes=len(olean) if sentinel.relative_to('.lake/build').as_posix() in row['build'] else 0,flag=row['env'].strip().splitlines()[-1],samples=3)
with concurrent.futures.ThreadPoolExecutor(3) as pool:rows=list(pool.map(exercise,cases.items()))
persist(stage/'result.json',dict(rows=rows,sha256=hashlib.sha256(olean).hexdigest(),bytes=len(olean),toolchain=(compiled/'lean-toolchain').read_text().strip()))
print([(r['case'],r['exit'],r['bytes']) for r in rows])
