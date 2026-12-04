from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile
fixture,w,out,archive=map(lambda x:Path(x).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
c=json.loads((fixture/'host-candidate.json').read_bytes());head=c['head'];base=c['base']
def git(*a):return subprocess.check_output(['git',*a],cwd=w,text=True).strip()
def sha(raw):return hashlib.sha256(raw).hexdigest()
assert git('rev-parse','HEAD')==head and not git('status','--porcelain')
env=dict(os.environ,SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()),MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1')
if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
def where(profile,tool,name):return Path(subprocess.check_output(['mise','-q','-C',w/profile,'exec',tool,'--','/bin/sh','-c','command -v "$1"','sh',name],env=env,text=True).strip())
preflight=os.environ.get('SCRIBE_ANALYZER_PREFLIGHT')
pin='.config/mise/conf.d/compiled-judge-runtime.toml'
sb='Meta/ReportProducers/scribe-published-inputs.json'
registry='Meta/ReportProducers/managed-analyzer-inputs.json'
dll='tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
if preflight:
 d=Path(preflight)
 released=d.parent/'analyzer-build-inputs/public'
 new_reg=d/'scribe-published-inputs.json';registration=d/'managed-analyzer-inputs.json';new_pin=d/'compiled-judge-runtime.toml'
 new_bin=d.parent/'source-producer/bin/trureturing-scribe';new=d.parent/'source-producer'/dll
 rt=out/'released-runtime';rt.mkdir(exist_ok=True)
 with tarfile.open(released/'trureturing-compiled-judge-runtime-macos-aarch64.tar.gz') as arc:arc.extractall(rt,filter='data')
else:
 new_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');new=new_bin.parent.parent/dll
 rt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
 new_reg=w/sb;registration=w/registry;new_pin=w/pin
new_sreg=new_reg.read_bytes();compiled_registration=registration.read_bytes();config=new_pin.read_text()
git('checkout','--quiet','--detach',base)
old_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');oldrt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
old=old_bin.parent.parent/dll;assert new!=old and rt!=oldrt
sc='lean-report-inputs.json';sb='Meta/ReportProducers/scribe-published-inputs.json'
registry='Meta/ReportProducers/managed-analyzer-inputs.json';selector='Meta/ReportProducers/lean-build-lock.json';pin='.config/mise/conf.d/compiled-judge-runtime.toml';blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
foreign='tools/lean-inspector/Inspector.lean';lock='Meta/tools-release.json'
known=json.loads((fixture/'source-files.json').read_bytes());primary='tools/Architecture/BannedSymbols.txt';assert len(known)==3 and primary in known
orig_sreg=(w/sb).read_bytes()
assert sha(archive.read_bytes())==json.loads((w/lock).read_bytes())['sha256']
rows=[];moved=[]
def check(key,binary,rc,diag='',path=blue,root=rt,ref=None):
 change=out/'changed.paths';change.write_bytes(path.encode()+b'\0');argv=[binary,'lean-inputs','--affected','--paths-from',change,'--base','HEAD']
 if binary.suffix=='.dll':argv.insert(0,'dotnet')
 r=subprocess.run(argv,cwd=w,env={**env,'TRURETURING_LEAN_MANAGED_RUNTIME':str(root)},capture_output=True)
 (out/(key+'.stdout')).write_bytes(r.stdout);(out/(key+'.stderr')).write_bytes(r.stderr)
 assert r.returncode==rc and diag.encode() in r.stderr,(key,r.returncode,r.stderr[-1400:])
 result=json.loads(r.stdout) if rc==0 else None
 if ref is not None:assert result==ref,(key,result,ref)
 rows.append(dict(case=key,exit=rc,targets=result['targets'] if result else None,diagnostic=diag));print(key,rc,flush=True);return result
def restore(*paths):git('restore','--source=HEAD','--staged','--worktree','--',*paths)
try:
 for path in [w/'tools',w/'build/tools-releases']:
  if path.exists():
   dst=out/('parked-'+path.name);assert not dst.exists();path.rename(dst);moved.append((path,dst))
 with tarfile.open(archive) as arc:
  members=[m for m in arc if m.isfile()];assert members and all(m.name.startswith('tools/') and '..' not in Path(m.name).parts for m in members)
  arc.extractall(w,members=members,filter='data');path=out/'members';path.write_bytes(b''.join(m.name.encode()+b'\0' for m in members))
 git('add','-f','--pathspec-from-file='+str(path),'--pathspec-file-nul');git('rm','-q',lock);git('commit','-qm','Replay the original managed analyzer rules from the historical inventory')
 assert all(sha((w/k).read_bytes())==v for k,v in known.items())
 value=(w/blue).read_bytes();(w/blue).write_bytes(value+b'\n');prior=check('original-physical',old,0,root=oldrt)
 declaration=b'    private static Formula All(';assert value.count(declaration)==1
 violation=value.replace(declaration,b'    private static System.Guid NonDeterministicId() => System.Guid.NewGuid();\n'+declaration)
 (w/blue).write_bytes(violation);check('original-sdk-rejected-rule',old,2,'RS0030',root=oldrt);(w/blue).write_bytes(value+b'\n')
 answers={f:check('old-source-'+str(i),old,0,path=f,root=oldrt) for i,f in enumerate(known)}
 assert all(len(plan['targets'])==18 for plan in answers.values())
 for f in known:
  git('rm','-q','--',f);check('original-missing-'+Path(f).name,old,2,f,root=oldrt);restore(f)
 git('rm','-q','--',*known)
 missing=primary
 check('original-without-sources',old,2,missing,root=oldrt)
 check('runtime-only-upgrade',old,2,missing)
 (w/sb).write_bytes(new_sreg);check('new-planner-without-registration',new,2,missing)
 restore(*known,blue,sb)
 (w/pin).write_text(config);(w/registry).write_bytes(compiled_registration);(w/sb).write_bytes(new_sreg)
 text=(w/sc).read_text();needle='        {"pattern": "'+selector+'", "optional": false},\n';assert text.count(needle)==1
 (w/sc).write_text(text.replace(needle,needle+needle.replace(selector,registry)));git('add','--',sc,sb,registry,pin);git('commit','-qm','Select the original managed analyzer rules from the independently locked build')
 (w/blue).write_bytes(value+b'\n');check('new-physical',new,0,ref=prior)
 git('rm','-q','--',*known);check('new-without-physical',new,0,ref=prior)
 check('new-launcher',new_bin,0,ref=prior)
 (w/blue).write_bytes(violation);check('adopted-sdk-rejected-rule',new,2,'RS0030');(w/blue).write_bytes(value+b'\n')
 for i,f in enumerate(known):check('adopted-source-'+str(i),new,0,path=f,ref=answers[f])
 for f in [registry,pin]:assert len(check('invalidate-'+Path(f).name,new,0,path=f)['targets'])==18
 check('runtime-only-rollback',new,2,'build-inputs',root=oldrt)
 temp=out/'changed-runtime';temp.mkdir(exist_ok=True)
 for name in ['managed','provenance.json','tools']:
  (temp/name).symlink_to(rt/name,target_is_directory=(rt/name).is_dir())
 shutil.copytree(rt/'build-inputs',temp/'build-inputs')
 for f in known:
  label=Path(f).name;installed=temp/'build-inputs'/f;raw=installed.read_bytes()
  installed.unlink();check('missing-installed-'+label,new,2,label,root=temp)
  installed.write_bytes(raw+b'\n');check('wrong-installed-'+label,new,2,'installed analyzer build input checksum does not match '+f,root=temp)
  installed.write_bytes(raw)
  binding=json.loads((w/registry).read_bytes());binding['files'][f]='0'*64
  (w/registry).write_text(json.dumps(binding));check('wrong-bind-'+label,new,2,'installed Scribe SDK rule checksum does not match '+f);restore(registry)
 for f in (*known,registry,pin):
  for kind in ('optional','excluded'):
   data=json.loads((w/sc).read_bytes());sel=data['producer_scopes']['lean-report']
   if kind=='excluded':sel['exclude'].append(f)
   else:next(i for i in sel['include'] if i['pattern']==f)['optional']=True
   (w/sc).write_text(json.dumps(data));check(kind+'-'+Path(f).name,new,2,'Lean project requires literal input '+f);restore(sc)
 for kind in ('omitted','additional','substituted'):
  binding=json.loads((w/registry).read_bytes())
  if kind!='additional':binding['files'].pop(primary)
  if kind!='omitted':binding['files']['tools/Architecture/ScribeScriptAllowlist.txt']='0'*64
  (w/registry).write_text(json.dumps(binding));check('invalid-set-'+kind,new,2,'missing analyzer registration' if kind=='substituted' else 'invalid analyzer input registration');restore(registry)
 lock_path='tools/StrataLint.Lean/packages.lock.json'
 git('rm','-q',lock_path);check('analyzer-and-lock-released',new,0,ref=prior)
 data=json.loads((w/sc).read_bytes());sel=data['producer_scopes']['lean-report'];sel['include']=[i for i in sel['include'] if i['pattern']!=selector]
 (w/sc).write_text(json.dumps(data));git('rm','-q',selector)
 check('analyzer-does-not-satisfy-lean-lock',new,2,lock_path);restore(selector,sc,lock_path)
 git('rm','-q',foreign);check('missing-other-required-file',new,2,foreign);restore(foreign)
 (w/sb).write_bytes(orig_sreg);check('rollback-planner',old,2,missing)
 restore(*known);check('rollback-restored-physical',old,0,ref=prior)
finally:
 change=git('diff','--name-only','HEAD').splitlines()
 if change:git('restore','--source=HEAD','--staged','--worktree','--',*change)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,archive=sha(archive.read_bytes()),build_files=len(known),members=len(members)),indent=2)+'\n')
