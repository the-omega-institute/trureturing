from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile
fixture,w,out,archive=map(lambda f:Path(f).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
c=json.loads((fixture/'host-candidate.json').read_bytes());head=c['head']
def git(*a):return subprocess.check_output(['git',*a],cwd=w,text=True).strip()
def sha(raw):return hashlib.sha256(raw).hexdigest()
assert git('rev-parse','HEAD')==head and not git('status','--porcelain')
env=dict(os.environ,SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()),MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1')
if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
def installed(at,tool,name):
 return Path(subprocess.check_output(['mise','-q','-C',w/at,'exec',tool,'--','/bin/sh','-c','command -v "$1"','sh',name],env=env,text=True).strip())
scb='Meta/ReportProducers/scribe-published-inputs.json'
new_sreg=(w/scb).read_bytes();sel_doc=(w/'Meta/ReportProducers/lean-report-selector.json').read_bytes()
new_bin=installed('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe')
rt=installed('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
git('checkout','--quiet','--detach',c['base'])
old_bin=installed('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe')
dll='tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
old=old_bin.parent.parent/dll;new=new_bin.parent.parent/dll;assert new!=old
project='tools/StrataLint.Lean/StrataLint.Lean.csproj';sel='tools/scripts/report/lean-report-selection.py';foreign='tools/StrataLint.Engine/packages.lock.json'
binding='Meta/ReportProducers/lean-report-selector.json';owner='Meta/ReportProducers/lean-managed-project.json';pin='.config/mise/conf.d/compiled-judge-runtime.toml'
sc='lean-report-inputs.json';sb='Meta/ReportProducers/scribe-published-inputs.json';blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
orig_sreg=(w/sb).read_bytes()
assert sha(archive.read_bytes())==json.loads((w/'Meta/tools-release.json').read_bytes())['sha256']
rows=[];moved=[]
def read_case(key,dll,rc,diag='',path=blue,root=rt,ref=None):
 change=out/'changed.paths';change.write_bytes(path.encode()+b'\0')
 argv=[dll,'lean-inputs','--affected','--paths-from',change,'--base','HEAD']
 if dll.suffix=='.dll':argv.insert(0,'dotnet')
 r=subprocess.run(argv,cwd=w,env={**env,'TRURETURING_LEAN_MANAGED_RUNTIME':str(root)},capture_output=True)
 (out/(key+'.stdout')).write_bytes(r.stdout);(out/(key+'.stderr')).write_bytes(r.stderr)
 assert r.returncode==rc and diag.encode() in r.stderr,(key,r.returncode,r.stderr[-1600:])
 result=json.loads(r.stdout) if not rc else None
 if ref is not None:assert result==ref,(key,result,ref)
 rows.append(dict(case=key,exit=rc,diagnostic=diag,targets=result['targets'] if result else None));print(key,rc,flush=True);return result
def restore(*paths):git('restore','--source=HEAD','--staged','--worktree','--',*paths)
try:
 for path in [w/'tools',w/'build/tools-releases']:
  if path.exists():
   dest=out/('saved-'+path.name);assert not dest.exists();path.rename(dest);moved.append((path,dest))
 with tarfile.open(archive) as arc:
  members=[m for m in arc if m.isfile()]
  assert members and all(m.name.startswith('tools/') and '..' not in Path(m.name).parts for m in members)
  arc.extractall(w,members=members,filter='data')
  paths=out/'members';paths.write_bytes(b''.join(m.name.encode()+b'\0' for m in members))
 git('add','-f','--pathspec-from-file='+str(paths),'--pathspec-file-nul')
 git('rm','-q','Meta/tools-release.json');git('commit','-qm','Exercise the report selector against genuine historical member bytes')
 base=git('rev-parse','HEAD');value=(w/blue).read_bytes()
 (w/blue).write_bytes(value+b'\n');prior=read_case('old-with-selector',old,0)
 git('rm','-q',sel);missing='required registration has no files after exclusions: '+sel
 read_case('old-without-selector',old,2,missing)
 (w/sb).write_bytes(new_sreg);read_case('old-registration-has-no-selector',new,2,missing)
 restore(sb,sel,blue)
 (w/binding).write_bytes(sel_doc);(w/sb).write_bytes(new_sreg)
 policy=(w/sc).read_bytes();needle=b'        {"pattern": "Meta/ReportProducers/lean-managed-project.json", "optional": false},\n'
 assert policy.count(needle)==1;(w/sc).write_bytes(policy.replace(needle,needle+needle.replace(owner.encode(),binding.encode())))
 git('add','--',sc,sb,binding);git('commit','-qm','Bind the original report selector to its independent release')
 (w/blue).write_bytes(value+b'\n');read_case('new-with-selector',new,0,ref=prior)
 git('rm','-q',sel);read_case('new-without-selector',new,0,ref=prior)
 read_case('normal-launcher',new_bin,0,ref=prior)
 for path in [sel,binding,pin]:
  plan=read_case('invalidation-'+Path(path).name,new,0,path=path);assert len(plan['targets'])==18
 fake=out/'runtime';(fake/'managed').mkdir(parents=True,exist_ok=True);(fake/sel).parent.mkdir(parents=True,exist_ok=True)
 for f in ['provenance.json','managed/StrataLint.Lean.dll',sel]:shutil.copy2(rt/f,fake/f)
 (fake/sel).write_bytes((fake/sel).read_bytes()+b'\n')
 read_case('changed-selector',new,2,'installed report selector checksum does not match',root=fake)
 (fake/sel).unlink();read_case('missing-installed-selector',new,2,'lean-report-selection.py',root=fake)
 git('rm','-q',foreign);read_case('missing-other-input',new,2,foreign);restore(foreign)
 for check,path in [('selector',sel),('binding',binding)]:
  data=json.loads((w/sc).read_bytes());items=data['producer_scopes']['lean-report']['include']
  next(i for i in items if i['pattern']==path)['optional']=True
  (w/sc).write_text(json.dumps(data));read_case('optional-'+check,new,2,'Lean project requires literal input '+path);restore(sc)
 (w/sb).write_bytes(orig_sreg);read_case('rollback-without-selector',old,2,missing)
 restore(sel);read_case('rollback-with-selector',old,0,ref=prior)
finally:
 changed=git('diff','--name-only','HEAD').splitlines()
 if changed:git('restore','--source=HEAD','--staged','--worktree','--',*changed)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,members=len(members),archive=sha(archive.read_bytes())),indent=2)+'\n')
