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
preflight=os.environ.get('SCRIBE_INSPECTOR_PREFLIGHT')
pin='.config/mise/conf.d/compiled-judge-runtime.toml'
sb='Meta/ReportProducers/scribe-published-inputs.json';sc='lean-report-inputs.json'
registry='Meta/ReportProducers/inspector-report-inputs.json';owner='Meta/ReportProducers/managed-analyzer-inputs.json'
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs';lock='Meta/tools-release.json'
dll='tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
rt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
if preflight:
 d=Path(preflight);new_bin=d.parent/'source-producer/bin/trureturing-scribe';new=d.parent/'source-producer'/dll
 new_sreg=(d/'scribe-published-inputs.json').read_bytes();registration=(d/'inspector-report-inputs.json').read_bytes()
else:
 new_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');new=new_bin.parent.parent/dll
 new_sreg=(w/sb).read_bytes();registration=(w/registry).read_bytes()
git('checkout','--quiet','--detach',base)
old_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');old=old_bin.parent.parent/dll
oldrt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent;assert rt==oldrt and new!=old
inputs=json.loads((fixture/'source-files.json').read_bytes());known=sorted(inputs);primary='tools/lean-inspector/Inspector.lean';assert primary in known and len(known)==18
orig_sreg=(w/sb).read_bytes();assert sha(archive.read_bytes())==json.loads((w/lock).read_bytes())['sha256']
rows=[];moved=[]
def check(key,binary,rc,diag='',path=blue,root=rt,ref=None):
 change=out/'changed.paths';change.write_bytes(path.encode()+b'\0');argv=[binary,'lean-inputs','--affected','--paths-from',change,'--base','HEAD']
 if binary.suffix=='.dll':argv.insert(0,'dotnet')
 r=subprocess.run(argv,cwd=w,env={**env,'TRURETURING_LEAN_MANAGED_RUNTIME':str(root)},capture_output=True)
 (out/(key+'.stdout')).write_bytes(r.stdout);(out/(key+'.stderr')).write_bytes(r.stderr)
 assert r.returncode==rc and diag.encode() in r.stderr,(key,r.returncode,r.stderr[-1400:])
 result=json.loads(r.stdout) if rc==0 else None
 if ref is not None:assert result==ref,(key,result,ref)
 rows.append(dict(case=key,exit=rc,targets=result['targets'] if result else None,programs=result['programs'] if result else None,diagnostic=diag));print(key,rc,flush=True);return result
def restore(*paths):git('restore','--source=HEAD','--staged','--worktree','--',*paths)
try:
 for path in [w/'tools',w/'build/tools-releases']:
  if path.exists():
   dst=out/('parked-'+path.name);assert not dst.exists();path.rename(dst);moved.append((path,dst))
 with tarfile.open(archive) as arc:
  members=[m for m in arc if m.isfile()];assert members and all(m.name.startswith('tools/') and '..' not in Path(m.name).parts for m in members)
  arc.extractall(w,members=members,filter='data');path=out/'members';path.write_bytes(b''.join(m.name.encode()+b'\0' for m in members))
 git('add','-f','--pathspec-from-file='+str(path),'--pathspec-file-nul');git('rm','-q',lock);git('commit','-qm','Replay the 18 original inspector report inputs')
 for name in known:
  original=w/name;mode='100755' if original.stat().st_mode&0o100 else '100644'
  assert inputs[name]=={'sha256':sha(original.read_bytes()),'mode':mode}
 value=(w/blue).read_bytes();(w/blue).write_bytes(value+b'\n');prior=check('original-physical',old,0)
 answers={f:check('old-source-'+str(i),old,0,path=f) for i,f in enumerate(known)};assert all(len(r['targets'])==18 for r in answers.values())
 assert answers[primary]['programs']==['Inspector'] and answers['tools/lean-inspector/ReportWorkspace.lean']['programs']==['ReportWorkspace']
 # The real installed Inspector imports this upstream module from its Lake dependency.
 dependency='tools/lean-inspector/LeanInformationAudit/RawArtifacts.lean'
 assert b'import LeanInformationAudit.RawArtifacts' in (w/primary).read_bytes()
 edge=check('old-upstream-module',old,0,path=dependency);assert 'Inspector' in edge['programs']
 # RawArtifacts is also transitively imported via the adjacent real inspector modules.
 # Remove all Inspector header imports when replacing its dependencies for this override case.
 override_bytes=b'import Experimental.HostSource\n'+b''.join(line for line in (w/primary).read_bytes().splitlines(keepends=True) if not line.startswith(b'import '))
 local_dep='tools/lean-inspector/Experimental/HostSource.lean'
 (w/primary).write_bytes(override_bytes)
 old_override=check('old-local-import-override',old,0,path=dependency);assert 'Inspector' not in old_override['programs']
 old_edited=check('old-new-local-import',old,0,path=local_dep);assert 'Inspector' in old_edited['programs']
 restore(primary)
 git('rm','-q','--',*known);check('original-without-inspector',old,2,primary)
 (w/sb).write_bytes(new_sreg);check('unregistered-planner',new,2,primary);restore(*known,blue,sb)
 (w/registry).write_bytes(registration);(w/sb).write_bytes(new_sreg)
 text=(w/sc).read_text();needle='        {"pattern": "'+owner+'", "optional": false},\n';assert text.count(needle)==1
 (w/sc).write_text(text.replace(needle,needle+needle.replace(owner,registry)));git('add','--',sc,sb,registry);git('commit','-qm','Register the actual inspector inputs from the independently installed runtime')
 (w/blue).write_bytes(value+b'\n');check('new-physical',new,0,ref=prior)
 git('rm','-q','--',*known);check('new-without-inspector',new,0,ref=prior);check('normal-launcher',new_bin,0,ref=prior)
 for i,f in enumerate(known):check('adopted-source-'+str(i),new,0,path=f,ref=answers[f])
 check('adopted-upstream-module',new,0,path=dependency,ref=edge)
 restore(primary);(w/primary).write_bytes(override_bytes)
 check('local-import-override',new,0,path=dependency,ref=old_override)
 check('new-local-import',new,0,path=local_dep,ref=old_edited)
 git('rm','-q','-f','--',primary)
 for f in [registry,pin]:assert len(check('invalidate-'+Path(f).name,new,0,path=f)['targets'])==18
 temp=out/'changed-runtime';shutil.copytree(rt,temp)
 target=temp/primary;original=target.read_bytes();target.unlink();check('absent-runtime-input',new,2,'Inspector.lean',root=temp)
 target.write_bytes(original+b'\n');check('altered-runtime-input',new,2,'inspector report input checksum does not match',root=temp);target.write_bytes(original)
 runnable=temp/'tools/lean-inspector/native.py';mode=runnable.stat().st_mode;runnable.chmod(mode&~0o111)
 check('wrong-executable-mode',new,2,'inspector report input checksum does not match',root=temp);runnable.chmod(mode)
 listing=temp/'runtime-files.txt';original=listing.read_bytes();listing.write_bytes(original.replace(primary.encode()+b'\n',b''))
 check('altered-runtime-manifest',new,2,'runtime file manifest checksum does not match',root=temp)
 bind=json.loads((w/registry).read_bytes());bind['manifest_sha256']=sha(listing.read_bytes());(w/registry).write_text(json.dumps(bind))
 check('missing-published-member',new,2,'unpublished inspector input '+primary,root=temp);restore(registry);listing.write_bytes(original)
 bind=json.loads((w/registry).read_bytes());bind['files_sha256']='0'*64;(w/registry).write_text(json.dumps(bind))
 check('wrong-scope-hash',new,2,'inspector report input checksum does not match');restore(registry)
 for kind,diag in [('optional','expected a unique required inspector input'),('omitted','inspector report input checksum does not match'),('duplicate','expected a unique required inspector input'),('excluded','Lean project requires literal input'),('extra','unpublished inspector input')]:
  data=json.loads((w/sc).read_bytes());sel=data['producer_scopes']['lean-report'];item=next(i for i in sel['include'] if i['pattern']==primary)
  if kind=='optional':item['optional']=True
  elif kind=='omitted':sel['include'].remove(item)
  elif kind=='duplicate':sel['include'].append(item)
  elif kind=='excluded':sel['exclude'].append(primary)
  else:sel['include'].append({'pattern':'tools/lean-inspector/unpublished-source.py','optional':False})
  (w/sc).write_text(json.dumps(data));check('invalid-'+kind,new,2,diag);restore(sc)
 for f in (registry,pin):
  data=json.loads((w/sc).read_bytes());sel=data['producer_scopes']['lean-report'];next(i for i in sel['include'] if i['pattern']==f)['optional']=True
  (w/sc).write_text(json.dumps(data));check('optional-'+Path(f).name,new,2,'Lean project requires literal input '+f);restore(sc)
 foreign='tools/scripts/report/lean-report-scoped.sh';git('rm','-q',foreign);check('other-required-consumer',new,2,foreign);restore(foreign)
 (w/sb).write_bytes(orig_sreg);check('rollback-planner',old,2,primary)
 restore(*known);check('rollback-with-physical',old,0,ref=prior)
finally:
 change=git('diff','--name-only','HEAD').splitlines()
 if change:git('restore','--source=HEAD','--staged','--worktree','--',*change)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,archive=sha(archive.read_bytes()),inspector_files=len(known),members=len(members)),indent=2)+'\n')
