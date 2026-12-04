from contextlib import ExitStack
import platform,shutil,tarfile,fcntl,hashlib,json,os,subprocess,sys,tempfile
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

REGISTERED={'tools/scripts/maintenance_log.py': 'a93f4f9ab43efd70dd64f80051da63185d9178062e6c3df9768511dca0cdc37f', 'tools/scripts/worktree/ModuleArtifactHashes.lean': 'cc27340e06fe130395a71da940c676e748b41a08ee809212d33ff48944dafccf', 'tools/scripts/worktree/cache_material.py': '2d7c9bed87775a303326d940aa1d29e46399ebb768c7bbb75e195e8587734873', 'tools/scripts/worktree/lean_actions.py': '61ad99e77c4f135bb1235dc796e4649526ad39dbda88b88f9468f1ea6b58447a', 'tools/scripts/worktree/lean_artifact_inventory.py': '261939b371688411002bf69bc43062750be9d22330c56431abeeee1d73ec8685', 'tools/scripts/worktree/lean_cache.py': 'f6b1c5a77b8ed75c7348c90051302677c676b0c326c39aeacbb4d8a9c2b1a5ac', 'tools/scripts/worktree/lean_cache_generation.py': '0413ffa40d61a10ca9b68340c80c6828030a60153b350bf12fb446a2a8be78d4', 'tools/scripts/worktree/lean_cache_release.py': '9312c28effd382a1437da8f72204941dbd76db22c65905ea06653c37ab9fc0b3', 'tools/scripts/worktree/lean_cache_release_io.py': 'ccad8db16ce40fb273b27343f34e9d158ecf5c44673215f337bd036174900e4d', 'tools/scripts/worktree/lean_cache_topology.py': '9edf3c20dbca12fd7728b580501a00a33a8ba643758f61fdb886d9ea461910f1', 'tools/scripts/worktree/lean_compile_layers.py': 'a60f9f3ea42fff639fd754b2e41bb5545b68fa0974f145497278a79f49e53163', 'tools/scripts/worktree/lean_generation_checkpoints.py': 'e7b595cad23fa09778cf4b8acbe563a850b537b1d9cb0b6c3e9aba5002f7c2b8', 'tools/scripts/worktree/lean_generation_facets.py': 'b084788f38c31ca01b57960345c43a2b3d46e657c92b86e6c9fa5d5d1755dfdc', 'tools/scripts/worktree/lean_generation_index.py': '28fbe086a9d9fcd4538293b3c08e954a1e08f5f11f33caab93bb6300b14c1179', 'tools/scripts/worktree/lean_generation_objects.py': '6c20dcc019c1ff696e397a54d31b1a8c466f4cac5462024a2a3dfa9628a96545', 'tools/scripts/worktree/lean_generation_plan.py': '76cd47d4058d14f28111a0d93e57720fd49784d82afbc080db55f911daf4a1c4', 'tools/scripts/worktree/lean_generation_remote.py': '9e3a21cd1307e09a46656653216e5acad3e7b2053286d75861d57f4194b77f54', 'tools/scripts/worktree/lean_module_cache.py': '7b12351d11d7642ddc7971eb7f30258062d36ec7e55f583f10f197bcc59dcb77', 'tools/scripts/worktree/lean_module_dag.py': '093ffdf1c50b3bc53c3be272fcd752be39361c4584a9ac9f1bfacdb253621213', 'tools/scripts/worktree/lean_module_remote.py': '4895739bc83cc7111fbcfb2608320c36883706540f4e39c644ce50cb2c43fc76', 'tools/scripts/worktree/lean_module_shards.py': '9355bf26a58cd40a7c4aa275e34adb0512f1de0c0df5bf07ef7120c10cfd19db', 'tools/scripts/worktree/lean_release_index.py': '9100f63a5333b6d0edcdcc79a5d17ea9338e4e132210d623e50d0cd3378519fd', 'tools/scripts/worktree/lean_release_sparse.py': '86a5d6f51286f301aadcb7e4d98dfe53d3a64f561faa0ff4cce0ee0359808f55', 'tools/scripts/worktree/lean_release_sparse_pack.py': '86ccd5768ce26a6b36b992253f6f7fa44cc3668ac88e61324d0e0f1c4c6918fd', 'tools/scripts/worktree/lean_release_volume_remote.py': '53791aabfec3cf4e29882cbab2e6b872b4284462f06d1e273e3024008cc83016', 'tools/scripts/worktree/lean_release_volumes.py': 'af1e103d63a4e1d167b6d76d63ae588f77e925b09e8e19c9fc2667db6963d41c'}
WORKER_RELEASE={'tag': 'compiled-judge-runtime-v0.1.0-alpha.8.pr.164', 'version': '0.1.0-alpha.8.pr.164', 'source': '544709d4b6a925d37fe13c194c3aa262812b5f29', 'pr': 164, 'run': 47286612492, 'files': {'linux-aarch64': {'name': 'trureturing-compiled-judge-runtime-linux-aarch64.tar.gz', 'bytes': 7165949, 'sha256': 'd12c3d2b1aa452c05d3851694af7d17148cb8019f8ed370b10e1a7a28fe686a5', 'url': 'https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiled-judge-runtime-v0.1.0-alpha.8.pr.164/trureturing-compiled-judge-runtime-linux-aarch64.tar.gz', 'job': 'https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/47286612492/job/144884693700'}, 'linux-x86_64': {'name': 'trureturing-compiled-judge-runtime-linux-x86_64.tar.gz', 'bytes': 7168463, 'sha256': 'c59069284aa88ed7cecef7978458fa5db40114c6b5427f258dd443dd4fd1211a', 'url': 'https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiled-judge-runtime-v0.1.0-alpha.8.pr.164/trureturing-compiled-judge-runtime-linux-x86_64.tar.gz', 'job': 'https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/47286612492/job/144884693904'}, 'macos-aarch64': {'name': 'trureturing-compiled-judge-runtime-macos-aarch64.tar.gz', 'bytes': 7141752, 'sha256': '6484463480ef09f1579ee0491b6572e1366be08f192a36b7153e167b6ee0d7de', 'url': 'https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/compiled-judge-runtime-v0.1.0-alpha.8.pr.164/trureturing-compiled-judge-runtime-macos-aarch64.tar.gz', 'job': 'https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/47286612492/job/144884694010'}}}
cases=[('d5','D5/S3/Arith/EuclidLemma.lean'),('reg','Reg/Support/DependentFamily.lean'),('empty','README.md')]
rows=[]
original={};standalone={}
def run(mode,case,td,expect=None):
 label,path=case;directory=td/(mode+'-'+label);directory.mkdir();changed=directory/'paths'
 changed.write_bytes(os.fsencode(path)+b'\0');plan,scope,targets=[directory/n for n in ['plan.json','scope.json','targets.txt']]
 p=subprocess.run(['python3','-B','.github/scripts/omega-consumer.py','--changed',changed,'--write-scope',scope,'--cache-targets',targets,'--dag-plan',plan],cwd=host,env=env,capture_output=True)
 (out/(mode+'-'+label+'.stderr')).write_bytes(p.stderr)
 row=dict(case=mode+'-'+label,exit=p.returncode)
 if expect:
  assert p.returncode and expect in p.stderr.decode(errors='replace') and not plan.exists(),(row,expect,p.stderr[-1200:])
  row['reason']=expect
 else:
  assert not p.returncode,(row,p.stderr[-1600:]);raw=json.loads(plan.read_bytes());units=raw['compiler_dag']['units']
  row.update(units=len(units),contexts={v['backend']:v['context'][3] for v in units.values()})
  for k,z in [('plan',plan),('scope',scope),('targets',targets)]:row[k]=hashlib.sha256(z.read_bytes()).hexdigest()
  assert bool(units)==(label!='empty')
  if mode=='original':original[label]=row
  elif mode in ['standalone','independent']:
   prior=original[label];assert row['scope']==prior['scope'] and row['targets']==prior['targets'] and row['units']==prior['units']
   assert (row['plan']==prior['plan'])==(not units)
   assert all(v!=prior['contexts'][k] for k,v in row['contexts'].items())
   if mode=='standalone':standalone[label]=row
   else:assert row['plan']==standalone[label]['plan'] and row['contexts']==standalone[label]['contexts']
  else:
   prior=original[label];assert all(row[k]==prior[k] for k in ['plan','scope','targets','contexts','units'])
 rows.append(row);print(row['case'],row['exit'],row.get('units'),flush=True)
route_controls = {}
def route(mode, path, expected_activation, reference=None):
 directory=out/('scope-'+mode)
 directory.mkdir(exist_ok=True)
 changed=directory/'paths';changed.write_bytes(os.fsencode(path)+b'\0')
 prefix=['python3','-B','.github/scripts/omega-consumer.py','--changed',changed]
 activation=subprocess.check_output([*prefix,'--activation'],cwd=host,env=env,text=True).strip()
 assert activation==expected_activation,(mode,activation)
 scope=directory/'scope.json';targets=directory/'targets.txt'
 subprocess.run([*prefix,'--write-scope',scope,'--cache-targets',targets],cwd=host,env=env,check=True)
 payload=json.loads(scope.read_bytes())
 names=payload['consumers']
 assert names==targets.read_text().splitlines()
 assert not payload['verify_release']
 if expected_activation=='run':
  assert {'D5','Reg'}<=set(name.split('.')[0] for name in names),(mode,len(names))
 else:
  assert not names
 row=dict(case=mode,exit=0,activation=activation,consumers=len(names),
          scope=hashlib.sha256(scope.read_bytes()).hexdigest(),targets=hashlib.sha256(targets.read_bytes()).hexdigest())
 if reference:
  assert {k:v for k,v in row.items() if k!='case'}=={k:v for k,v in route_controls[reference].items() if k!='case'}
 route_controls[mode]=row
 rows.append(row);print(mode,activation,len(names),flush=True)

def worker_contents(td):
 plat='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
 asset=WORKER_RELEASE['files'][plat]
 subprocess.run(['gh','release','download',WORKER_RELEASE['tag'],'-R','the-omega-institute/trureturing-harness-lean','-p',asset['name'],'-D',td],check=True,cwd=host)
 archive=td/asset['name'];assert hashlib.sha256(archive.read_bytes()).hexdigest()==asset['sha256']
 with tarfile.open(archive) as f:
  for name,checksum in REGISTERED.items():
   data=f.extractfile(name).read();assert hashlib.sha256(data).hexdigest()==checksum
   actual=host/name;actual.parent.mkdir(parents=True,exist_ok=True);actual.write_bytes(data)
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
 for case in cases:run('original',case,td)
 route('original-profile','Meta/omega-compiler-context/mise.toml','skip')
 route('original-shared','.github/scripts/omega-consumer.py','run')
 with ExitStack() as tmp:
  park(tmp,host/'Meta/tools-release.json',td/'first-pin')
  for case in cases:run('original-nopin',case,td,"Meta/tools-release.json" if case[0]!='empty' else None)
 git('switch','--quiet','--detach',c['head'])
 route('candidate-profile','Meta/omega-compiler-context/mise.toml','run','original-shared')
 route('candidate-readme','README.md','skip','original-profile')
 with ExitStack() as tmp:
  park(tmp,host/'tools/scripts/worktree/lean_generation_plan.py',td/'old-json')
  for case in cases:run('candidate',case,td)
 git('switch','--quiet','--detach',c['nopin'])
 for case in cases:run('standalone',case,td)
 # Replace only worker materials with the authentic independent public package.
 with ExitStack() as tmp:
  for j,n in enumerate(REGISTERED):park(tmp,host/n,td/('aggregate-member-'+str(j)))
  worker_contents(td)
  for case in cases:run('independent',case,td)
  with ExitStack() as bad:
   path=host/'tools/scripts/worktree/lean_module_shards.py';park(bad,path,td/'independent-shards')
   for case in cases[:2]:run('missing-worker',case,td,'compiler worker input tools/scripts/worktree/lean_module_shards.py')
   path.write_bytes(b'changed worker source\n')
   for case in cases[:2]:run('changed-worker',case,td,'differs from its registered source')
  run('worker-restored',cases[2],td)
 git('switch','--quiet','--detach',c['rollback'])
 for case in cases:run('rollback',case,td)
 route('removed-profile','Meta/omega-compiler-context/mise.toml','run','original-shared')
 assert len(rows)==28
 result=out/'results.json';part=result.with_suffix('.part');part.write_text(json.dumps(rows,indent=2)+'\n');part.replace(result)
