from contextlib import ExitStack
from pathlib import Path
import fcntl,hashlib,json,os,shutil,subprocess,sys,tempfile
PRIOR_PUBLIC={'tag': 'report-prepare-v0.1.0-alpha.2.pr.185', 'source': 'ac0a26f620cac53073c1e71e64294b7435dc09b1', 'tested': 'b745ca5ee7ce238754792a2a4b34f6b4857f1927', 'run': 47360527058, 'url': 'https://github.com/the-omega-institute/trureturing-harness-lean/releases/tag/report-prepare-v0.1.0-alpha.2.pr.185', 'files': {'linux-aarch64': {'name': 'trureturing-report-prepare-linux-aarch64', 'sha256': '0883b55772b207d6d2e808f8ecdf8b3b5827bb198f4b07bba791303dbd2322f1', 'job': 'https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/47360527058/job/145136494641', 'url': 'https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/report-prepare-v0.1.0-alpha.2.pr.185/trureturing-report-prepare-linux-aarch64'}, 'linux-x86_64': {'name': 'trureturing-report-prepare-linux-x86_64', 'sha256': 'bab6120d250f6fa6dcdd3828c9d3a3159fde13d688668c9d416aacf4ceefac59', 'job': 'https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/47360527058/job/145136495242', 'url': 'https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/report-prepare-v0.1.0-alpha.2.pr.185/trureturing-report-prepare-linux-x86_64'}, 'macos-aarch64': {'name': 'trureturing-report-prepare-macos-aarch64', 'sha256': 'c10d33c4925ce73df34cd1326f7f6b03788938e861f4b7b85ad098e138e9fc36', 'job': 'https://github.com/the-omega-institute/trureturing-harness-lean/actions/runs/47360527058/job/145136495296', 'url': 'https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/report-prepare-v0.1.0-alpha.2.pr.185/trureturing-report-prepare-macos-aarch64'}}}
local=len(sys.argv)>1
if local:
 d=Path(__file__).resolve().parent;r=d.parent;host=r/'filemap-job-install/disposable';out=d/('host-'+sys.argv[1])/'mac';src=out.parent/'candidate.json'
 subprocess.run(['node',r/'wait-dir-file.cjs',src],check=True);refs=json.loads(src.read_bytes())['refs']
else:
 host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';refs=json.loads(os.environ['PREPARE_REFS'])
out.mkdir(parents=True,exist_ok=True);env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_ACTIVATE_AGGRESSIVE='1',PYTHONDONTWRITEBYTECODE='1',STRATALINT_CACHE_WRITES='false')
for k in ['FULL_BUILD','LEAN_TARGETS','STRATALINT_LEAN_BUILD_TARGETS','STRATALINT_LEAN_PRODUCER_DLL','STRATALINT_LEAN_SCOPE_SELECTOR']:env.pop(k,None)
if local:
 managed=r/'filemap-report-declaration/native-install/managed/StrataLint.Lean.dll'
 assert hashlib.sha256(managed.read_bytes()).hexdigest()=='d5f876b9b5452dd9a6256e6c2a9ee633e964cff3238996f600321d1beaf22346'
 env.update(STRATALINT_LEAN_PRODUCER_DLL=str(managed),UseSharedCompilation='false',DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1')
 env['PATH']='/opt/homebrew/bin:'+env['PATH']
 for key in ['data','cache','state']:env['MISE_'+key.upper()+'_DIR']=str(r/'frozen-retirement'/('mise-'+key))
def git(*aa):return subprocess.check_output(['git',*aa],cwd=host,text=True).strip()
def park(st,path,target):
 if path.exists() or path.is_symlink():path.rename(target)
 def back():
  if path.exists() or path.is_symlink():path.rename(target.with_name(target.name+'.generated'))
  if target.exists() or target.is_symlink():target.rename(path)
 st.callback(back)
rows=[];pin=host/'Meta/tools-release.json';decl=host/'lean-report-inputs.json'
with ExitStack() as stack:
 if local:
  lock=stack.enter_context((host.parent/'make-host.lock').open('a'));fcntl.flock(lock,fcntl.LOCK_EX)
 td=Path(stack.enter_context(tempfile.TemporaryDirectory(dir=out.parent)))
 old=git('rev-parse','HEAD');assert not git('status','--porcelain')
 stack.callback(git,'switch','-q','--detach',old);git('switch','-q','--detach',refs['original'])
 for rel in ['tools','build/tools-releases']:park(stack,host/rel,td/('original-'+Path(rel).name))
 bindir=td/'bin';bindir.mkdir()
 py=shutil.which('python3',path=env['PATH']);assert py and Path(py).is_file()
 (bindir/'bash').write_text('#!'+py+'''
import os,sys,json
from pathlib import Path
if sys.argv[1:3] not in (['tools/scripts/worktree/lean-cache-run.sh','--build-report-programs'],['tools/scripts/worktree/lean-cache-run.sh','--build-report-modules']):
 os.execv('/bin/bash',['bash',*sys.argv[1:]])
mode=sys.argv[2];values=json.loads(Path(sys.argv[3]).read_bytes()) if mode=='--build-report-modules' else sys.argv[3:]
with open(os.environ['AUDIT_ARGUMENTS'],'a') as f:print(json.dumps([mode,values],separators=(',',':')),file=f)
''');(bindir/'bash').chmod(0o755)
 (bindir/'python3').write_text('#!'+py+'''
import os,sys
from pathlib import Path
if sys.argv[1:4]==['-I','-B','-c'] and "tools/scripts/report/lean-report-selection.py" in sys.argv[4]:
 with open(os.environ['AUDIT_READER'],'a') as f:print('registered Python reader',file=f)
 if os.environ['REJECT_LEGACY']=='1':
  print('historical embedded module reader intentionally unavailable',file=sys.stderr);sys.exit(84)
os.execv('''+repr(py)+''',['python3',*sys.argv[1:]])
''');(bindir/'python3').chmod(0o755)
 def run(label,key,*,denied=False,mode='full',expected=0):
  ref=refs[key];git('switch','-q','--detach',ref)
  calls=out/(label+'-arguments.jsonl');reader=out/(label+'-legacy.log');calls.unlink(missing_ok=True);reader.unlink(missing_ok=True)
  overrides=env|dict(PATH=str(bindir)+':'+env['PATH'],AUDIT_ARGUMENTS=str(calls),AUDIT_READER=str(reader),REJECT_LEGACY=str(int(denied)))
  with ExitStack() as clean:
   if mode in ['missing','scalar']:
    src=decl.read_bytes();clean.callback(decl.write_bytes,src);value=json.loads(src)
    if mode=='missing':value['report_modules']['include'].append(dict(pattern='AbsentRegisteredModule.lean',optional=False))
    elif mode=='symlink':
     link=host/'NativeInventorySymlink.lean';assert not link.exists();link.symlink_to(host/'Trureturing.lean');clean.callback(link.unlink);value['report_modules']['include'].append(dict(pattern=link.name,optional=False))
    if mode=='scalar':decl.write_text('null')
    else:decl.write_text(json.dumps(value))
   args=['make','lean-report-prepare']+([] if mode=='guard' else ['FULL_BUILD=1'])
   plan=subprocess.check_output(['make','-n',*args[1:]],cwd=host,env=overrides,text=True)
   proc=subprocess.run(args,cwd=host,env=overrides,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
   (out/(label+'.log')).write_bytes(proc.stdout)
   assert proc.returncode==expected,(label,proc.returncode,proc.stdout[-1650:])
   records=[json.loads(l) for l in calls.read_bytes().splitlines()] if calls.exists() else []
   cnt=[len(v) for _,v in records];row=dict(case=label,exit=proc.returncode,aggregate=pin.exists(),runtime='prepare-full' in plan,legacy_calls=(len(reader.read_text().splitlines()) if reader.exists() else 0),counts=cnt)
   if expected==0:
    assert [k for k,v in records]==['--build-report-programs','--build-report-modules'] and cnt[0]==6 and cnt[1]>=30570,(label,cnt)
    row['arguments_sha']=hashlib.sha256(json.dumps(records,sort_keys=True,separators=(',',':')).encode()).hexdigest()
   else:
    assert not records
    msg={'guard':'full build requires explicit FULL_BUILD=1','missing':'required registration has no files','symlink':'symlink','duplicate':'duplicate','scalar':'lean-report build:'}[mode] if mode!='full' else 'historical embedded module reader intentionally unavailable'
    assert msg.encode() in proc.stdout,(label,msg,proc.stdout[-600:]);row['reason']=msg
   rows.append(row);print(row,flush=True)
 run('historical-declared','original')
 # Historical Python-based and separately issued native executables use the same real checkout and managed DLL.
 platform='macos-aarch64' if sys.platform=='darwin' else 'linux-aarch64'
 asset=PRIOR_PUBLIC['files'][platform];original=td/asset['name']
 subprocess.run(['gh','release','download',PRIOR_PUBLIC['tag'],'-R','the-omega-institute/trureturing-harness-lean','-p',asset['name'],'-D',td],check=True)
 assert hashlib.sha256(original.read_bytes()).hexdigest()==asset['sha256'];original.chmod(0o755)
 producer=managed if local else host/'tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll'
 assert producer.is_file()
 documents=['null','true','false','42',' -1.25e7\n','NaN','Infinity','-Infinity','[]','"text"','{}','','tru','null false','nan','1x','1e','1.']
 expected=[1]*8+[2]*10
 def raw_cases(label,binary,want):
  before=decl.read_bytes();codes=[]
  try:
   for n,src in enumerate(documents):
    decl.write_text(src)
    cp=subprocess.run([binary,'--full'],cwd=host,env=env|dict(FULL_BUILD='1',STRATALINT_LEAN_PRODUCER_DLL=str(producer)),capture_output=True)
    (out/(label+'-doc-'+str(n)+'.log')).write_bytes(cp.stderr)
    codes.append(cp.returncode)
  finally:decl.write_bytes(before)
  assert codes==want,(label,codes,want)
  rows.append(dict(case=label,exit=0,codes=codes))
 raw_cases('raw-historical',original,expected)
 for key in ['original','candidate','rollback']:
  git('switch','-q','--detach',refs[key])
  profile=host/'Meta/report-prepare'
  subprocess.run(['mise','-C',profile,'install','http:trureturing-report-prepare'],check=True,cwd=host,env=env)
  exe=subprocess.check_output(['mise','-C',profile,'which','trureturing-report-prepare','--tool','http:trureturing-report-prepare'],cwd=host,env=env,text=True).strip()
  raw_cases('raw-'+key,exe,expected if key=='candidate' else [2]*len(documents))
 with ExitStack() as retired:
  for rel in ['tools','build/tools-releases','Meta/tools-release.json']:park(retired,host/rel,td/('historical-'+Path(rel).name))
  for key in ['original','candidate','rollback']:
   run(key+'-full',key)
   for mode in ['missing','scalar']:run(key+'-'+mode,key,mode=mode,expected=2)

  footprint=dict(pin=pin.exists(),archive_stamp=(host/'tools/.release-sha256').exists(),archives=[p.name for p in (host/'build/tools-releases').glob('*.tar.gz')],workspace_reader=(host/'tools/scripts/report/lean-report-selection.py').is_file())
  (out/'retired-footprint.json').write_text(json.dumps(footprint,indent=2)+'\n')
  assert not footprint['pin'] and not footprint['archive_stamp'] and not footprint['archives'] and footprint['workspace_reader'],footprint
 assert len(rows)==14
 assert len({x['arguments_sha'] for x in rows if 'arguments_sha' in x})==1
 assert all(x['legacy_calls']==0 for x in rows if 'legacy_calls' in x)

assert git('rev-parse','HEAD')==old and not git('status','--porcelain')
part=out/'results.part';part.write_text(json.dumps(rows,indent=2)+'\n');part.replace(out/'results.json')
