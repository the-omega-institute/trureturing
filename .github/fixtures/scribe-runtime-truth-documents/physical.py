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
preflight=os.environ.get('SCRIBE_TRUTH_PREFLIGHT')
pin='.config/mise/conf.d/compiled-judge-runtime.toml'
sb='Meta/ReportProducers/scribe-published-inputs.json'
registry='Meta/ReportProducers/truth-compiled-sources.json'
dll='tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
if preflight:
 d=Path(preflight)
 released=d.parent/'truth-symbols/public'
 new_reg=d/'scribe-published-inputs.json';registration=d/'truth-compiled-sources.json';new_pin=d/'compiled-judge-runtime.toml'
 new_bin=d.parent/'source-producer/bin/trureturing-scribe';new=d.parent/'source-producer'/dll
 rt=out/'released-runtime';rt.mkdir(exist_ok=True)
 with tarfile.open(released/'trureturing-compiled-judge-runtime-macos-aarch64.tar.gz') as arc:arc.extractall(rt,filter='data')
else:
 new_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');new=new_bin.parent.parent/dll
 rt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
 new_reg=w/sb;registration=w/registry;new_pin=w/pin
new_sreg=new_reg.read_bytes();compiled_registration=registration.read_bytes();config=new_pin.read_text()
import tomllib
settings=tomllib.loads(config)['tools']['http:trureturing-compiled-judge-runtime']
other=settings['platforms']['linux-x64'];url=other['url'].split('?')[0];alternate=(released if preflight else out)/url.rsplit('/',1)[1]
if not alternate.exists():subprocess.run(['gh','release','download',url.split('/download/')[1].split('/')[0],'-R','the-omega-institute/trureturing-harness-lean','-p',alternate.name,'-D',out],check=True)
assert sha(alternate.read_bytes())==other['checksum'].split(':')[1]
git('checkout','--quiet','--detach',base)
old_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');oldrt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
old=old_bin.parent.parent/dll;assert new!=old and rt!=oldrt
sc='lean-report-inputs.json';sb='Meta/ReportProducers/scribe-published-inputs.json';physical='tools/Trureturing.Truth/';pattern=physical+'**/*.cs'
registry='Meta/ReportProducers/truth-compiled-sources.json';selector='Meta/ReportProducers/engine-compiled-sources.json';pin='.config/mise/conf.d/compiled-judge-runtime.toml';blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
foreign='tools/StrataLint.Engine/packages.lock.json';lock='Meta/tools-release.json'
known=json.loads((fixture/'source-files.json').read_bytes());assert len(known)==20
orig_sreg=(w/sb).read_bytes()
assert sha(archive.read_bytes())==json.loads((w/lock).read_bytes())['sha256']
host_pin=json.loads((w/lock).read_bytes())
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
 git('add','-f','--pathspec-from-file='+str(path),'--pathspec-file-nul');git('rm','-q',lock);git('commit','-qm','Replay the 20 Truth compiler inputs from the historical inventory')
 if c.get('phase') == 'formal':
  from archive_documents import verify_host_documents
  provenance=verify_host_documents(w,host_pin,physical,known)
 else:
  assert all(sha((w/k).read_bytes())==v for k,v in known.items())
  provenance=dict(source=host_pin['source_sha'],members=len(known),different_contents={})
 edits={}
 for index,f in enumerate(provenance['different_contents']):
  before=(w/f).read_bytes()
  (w/f).write_bytes(before+b'\n')
  edits[f]=check('original-edited-document-'+str(index),old,0,path=f,root=oldrt)
  (w/f).write_bytes(before)
 value=(w/blue).read_bytes();(w/blue).write_bytes(value+b'\n');prior=check('original-physical',old,0,root=oldrt)
 answers={f:check('old-source-'+str(i),old,0,path=f,root=oldrt) for i,f in enumerate(known)}
 assert all(len(plan['targets'])==18 for plan in answers.values())
 git('rm','-q','--',*known)
 missing='required registration has no files after exclusions: '+pattern
 check('original-without-sources',old,2,missing,root=oldrt)
 check('runtime-only-upgrade',old,2,missing)
 (w/sb).write_bytes(new_sreg);check('new-planner-without-registration',new,2,missing)
 restore(*known,blue,sb)
 (w/pin).write_text(config);(w/registry).write_bytes(compiled_registration);(w/sb).write_bytes(new_sreg)
 text=(w/sc).read_text();needle='        {"pattern": "'+selector+'", "optional": false},\n';assert text.count(needle)==1
 (w/sc).write_text(text.replace(needle,needle+needle.replace(selector,registry)));git('add','--',sc,sb,registry,pin);git('commit','-qm','Select the actual 21 compiled Lean inputs from their matched PDB')
 (w/blue).write_bytes(value+b'\n');check('new-physical',new,0,ref=prior)
 for index,(f,plan) in enumerate(edits.items()):
  before=(w/f).read_bytes()
  (w/f).write_bytes(before+b'\n')
  check('candidate-edited-document-'+str(index),new,0,path=f,ref=plan)
  (w/f).write_bytes(before)
 git('rm','-q','--',*known);check('new-without-physical',new,0,ref=prior)
 for index,(f,plan) in enumerate(edits.items()):
  check('candidate-deleted-document-'+str(index),new,0,path=f,ref=plan)
 check('new-launcher',new_bin,0,ref=prior)
 for i,f in enumerate(known):check('adopted-source-'+str(i),new,0,path=f,ref=answers[f])
 for f in [registry,pin]:assert len(check('invalidate-'+Path(f).name,new,0,path=f)['targets'])==18
 check('runtime-only-rollback',new,2,'Trureturing.Truth.pdb',root=oldrt)
 temp=out/'changed-runtime';(temp/'managed').mkdir(parents=True,exist_ok=True)
 for f in ['provenance.json','managed/StrataLint.Lean.dll','managed/StrataLint.Lean.pdb','managed/Trureturing.Truth.dll','managed/Trureturing.Truth.pdb','managed/StrataLint.Engine.dll','managed/StrataLint.Engine.pdb','tools/scripts/report/lean-report-selection.py']:
  (temp/f).parent.mkdir(exist_ok=True,parents=True);shutil.copy2(rt/f,temp/f)
 symbols=temp/'managed/Trureturing.Truth.pdb';original=symbols.read_bytes();symbols.write_bytes(original+b'\n')
 check('wrong-symbols',new,2,'Truth portable PDB checksum does not match',root=temp)
 platform='macos-arm64' if sys.platform=='darwin' else 'linux-arm64'
 for key,data in [('different-platform',None),('different-project',(temp/'managed/StrataLint.Lean.pdb').read_bytes())]:
  if data is None:
   with tarfile.open(alternate) as pack:data=pack.extractfile('managed/Trureturing.Truth.pdb').read()
  symbols.write_bytes(data);bind=json.loads((w/registry).read_bytes());bind['symbols_sha256'][platform]=sha(data)
  (w/registry).write_text(json.dumps(bind));check(key,new,2,'portable PDB does not belong to the installed Truth assembly',root=temp);restore(registry)
 symbols.write_bytes(original)
 binary=temp/'managed/Trureturing.Truth.dll';binary.write_bytes(binary.read_bytes()+b'\n')
 check('changed-assembly',new,2,'Truth managed assembly does not match',root=temp)
 bind=json.loads((w/registry).read_bytes());bind['sources_sha256']='0'*64;(w/registry).write_text(json.dumps(bind))
 check('wrong-project-documents',new,2,'compiled Truth project source checksum does not match');restore(registry)
 dependencies={}
 for project,manifest,count in [('StrataLint.Lean','Meta/ReportProducers/lean-compiled-sources.json',21),('StrataLint.Engine',selector,108)]:
  paths=sorted(str(path.relative_to(w)) for path in (w/'tools'/project).rglob('*.cs'));assert len(paths)==count
  git('rm','-q','--',*paths);dependencies[project]=(manifest,paths)
 check('all-three-projects-published',new,0,ref=prior)
 for project,(manifest,paths) in dependencies.items():
  data=json.loads((w/sc).read_bytes());selection=data['producer_scopes']['lean-report']
  selection['include']=[i for i in selection['include'] if i['pattern']!=manifest];(w/sc).write_text(json.dumps(data));git('rm','-q',manifest)
  check('truth-does-not-satisfy-'+project,new,2,'required registration has no files after exclusions: tools/'+project+'/**/*.cs')
  restore(manifest,sc)
 for manifest,paths in dependencies.values():restore(*paths)
 for name in ['optional','excluded','binding']:
  a=json.loads((w/sc).read_bytes());sel=a['producer_scopes']['lean-report']
  if name=='excluded':sel['exclude'].append(next(iter(known)))
  else:next(row for row in sel['include'] if row['pattern']==(registry if name=='binding' else pattern))['optional']=True
  (w/sc).write_text(json.dumps(a));check('invalid-'+name,new,2,'Lean project requires literal input' if name=='binding' else 'compiled runtime sources require the complete '+pattern);restore(sc)
 git('rm','-q',foreign);check('missing-other-required-file',new,2,foreign);restore(foreign)
 (w/sb).write_bytes(orig_sreg);check('rollback-planner',old,2,missing)
 restore(*known);check('rollback-restored-physical',old,0,ref=prior)
finally:
 change=git('diff','--name-only','HEAD').splitlines()
 if change:git('restore','--source=HEAD','--staged','--worktree','--',*change)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,archive=sha(archive.read_bytes()),truth_sources=len(known),members=len(members),host_documents=provenance),indent=2)+'\n')
