from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile
fixture,w,out,archive=map(lambda x:Path(x).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
c=json.loads((fixture/'host-candidate.json').read_bytes());head=c['head'];base=c['base']
def git(*a):return subprocess.check_output(['git',*a],cwd=w,text=True).strip()
def sha(raw):return hashlib.sha256(raw).hexdigest()
assert git('rev-parse','HEAD')==head and not git('status','--porcelain')
env=dict(os.environ,SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()),MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1')
if sys.platform=='darwin':
 env['PATH']='/opt/homebrew/bin:'+env['PATH']
 env['UseSharedCompilation']='false'
def where(profile,tool,name):return Path(subprocess.check_output(['mise','-q','-C',w/profile,'exec',tool,'--','/bin/sh','-c','command -v "$1"','sh',name],env=env,text=True).strip())
preflight=os.environ.get('SCRIBE_PAIRED_REPORT_PREFLIGHT')
pin='.config/mise/conf.d/compiled-judge-runtime.toml'
sb='Meta/ReportProducers/scribe-published-inputs.json';sc='lean-report-inputs.json'
registry='Meta/ReportProducers/report-shell-inputs.json';owner='Meta/ReportProducers/inspector-report-inputs.json'
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs';lock='Meta/tools-release.json'
dll='tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
rt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
if preflight:
 d=Path(preflight);new_bin=d.parent/'source-producer/bin/trureturing-scribe';new=d.parent/'source-producer'/dll
 new_sreg=(d/'scribe-published-inputs.json').read_bytes();registration=(d/'report-shell-inputs.json').read_bytes()
else:
 new_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');new=new_bin.parent.parent/dll
 new_sreg=(w/sb).read_bytes();registration=(w/registry).read_bytes()
git('checkout','--quiet','--detach',base)
old_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');old=old_bin.parent.parent/dll
oldrt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent;assert rt==oldrt and new!=old
inputs=json.loads((fixture/'source-files.json').read_bytes());known=sorted(inputs);primary='tools/scripts/lean-report-pair.sh';assert known==[primary]
orig_sreg=(w/sb).read_bytes();orig_reg=(w/registry).read_bytes();assert sha(archive.read_bytes())==json.loads((w/lock).read_bytes())['sha256']
profile='Meta/frozen-workspace/mise.toml';workspace=None
rows=[];moved=[]
def check(key,binary,rc,diag='',path=blue,root=rt,shell=None,ref=None):
 change=out/'changed.paths';change.write_bytes(path.encode()+b'\0');argv=[binary,'lean-inputs','--affected','--paths-from',change,'--base','HEAD']
 if binary.suffix=='.dll':argv.insert(0,'dotnet')
 r=subprocess.run(argv,cwd=w,env={**env,'TRURETURING_LEAN_MANAGED_RUNTIME':str(root),'TRURETURING_SCRIBE_REPORT_WORKSPACE':str(workspace if shell is None else shell)},capture_output=True)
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
 git('add','-f','--pathspec-from-file='+str(path),'--pathspec-file-nul');git('rm','-q',lock)
 assert (w/profile).is_file();git('commit','-qm','Replay the historical paired report command')
 workspace=where('Meta/frozen-workspace','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
 assert workspace!=rt
 for name in known:
  original=w/name;mode='100755' if original.stat().st_mode&0o100 else '100644'
  assert inputs[name]=={'sha256':sha(original.read_bytes()),'mode':mode}
 value=(w/blue).read_bytes();(w/blue).write_bytes(value+b'\n');prior=check('original-physical',old,0)
 answers={f:check('old-source-'+str(i),old,0,path=f) for i,f in enumerate(known)};assert all(len(r['targets'])==18 for r in answers.values())
 git('rm','-q','--',*known);check('original-without-report-shells',old,2,primary)
 (w/sb).write_bytes(new_sreg);check('unregistered-planner',new,2,primary);restore(*known,blue,sb)
 (w/registry).write_bytes(registration);(w/sb).write_bytes(new_sreg);git('add','--',sb,registry);git('commit','-qm','Select the independent paired report command in the existing declaration')
 (w/blue).write_bytes(value+b'\n');check('new-physical',new,0,ref=prior)
 git('rm','-q','--',*known);check('new-without-report-shells',new,0,ref=prior);check('normal-launcher',new_bin,0,ref=prior)
 for i,f in enumerate(known):check('adopted-source-'+str(i),new,0,path=f,ref=answers[f])
 for f in [registry,profile,pin]:assert len(check('invalidate-'+Path(f).name,new,0,path=f)['targets'])==18
 temp=out/'changed-workspace';shutil.copytree(workspace,temp)
 for i,path in enumerate(known):
  target=temp/path;original=target.read_bytes();mode=target.stat().st_mode;target.unlink()
  check('missing-shell-'+str(i),new,2,Path(path).name,shell=temp)
  target.write_bytes(original+b'\n');target.chmod(mode);check('altered-shell-'+str(i),new,2,'report shell input checksum does not match',shell=temp)
  target.write_bytes(original);target.chmod(mode&~0o111);check('nonexecutable-shell-'+str(i),new,2,'report shell input checksum does not match',shell=temp);target.chmod(mode)
 target=temp/'provenance.json';original=target.read_bytes();target.write_bytes(original+b'\n');check('altered-source-provenance',new,2,'workspace provenance checksum does not match',shell=temp);target.write_bytes(original)
 check('compiler-runtime-does-not-supply-report-shells',new,2,shell=rt)
 check('report-workspace-does-not-supply-compiler-materials',new,2,root=workspace)
 prop=(w/profile).read_bytes();git('rm','-q',profile);check('missing-workspace-profile',new,2,profile);restore(profile)
 bind=json.loads((w/registry).read_bytes());bind['files_sha256']='0'*64;(w/registry).write_text(json.dumps(bind));check('wrong-scope-hash',new,2,'report shell input checksum does not match');restore(registry)
 for kind,diag in [('optional','expected a unique required report shell input'),('omitted','additional report script requires a native literal input'),('duplicate','expected a unique required report shell input'),('excluded','Lean project requires literal input'),('extra','unpublished-command.sh')]:
  data=json.loads((w/sc).read_bytes());sel=data['producer_scopes']['lean-report'];item=next(i for i in sel['include'] if i['pattern']==primary)
  if kind=='optional':item['optional']=True
  elif kind=='omitted':sel['include'].remove(item)
  elif kind=='duplicate':sel['include'].append(item)
  elif kind=='excluded':sel['exclude'].append(primary)
  else:sel['include'].append({'pattern':'tools/scripts/report/unpublished-command.sh','optional':False})
  (w/sc).write_text(json.dumps(data));check('invalid-'+kind,new,2,diag);restore(sc)
 for kind,extra,diag in [
  ('empty',[],'invalid report shell registration'),('duplicate',[primary,primary],'invalid or duplicate input registration'),
  ('glob',['tools/scripts/*.sh'],'invalid or duplicate input registration'),('bracket',['tools/scripts/[a].sh'],'invalid additional report script'),
  ('outside',['tools/lean-inspector/native.py'],'invalid additional report script'),('previous-owner',['tools/scripts/report/lean-report-selection.py'],'invalid additional report script'),
  ('unregistered',['tools/scripts/unpublished-command.sh'],'additional report script requires a native literal input')]:
  bind=json.loads(registration);bind['additional_scripts']=extra;(w/registry).write_text(json.dumps(bind));check('declared-'+kind,new,2,diag);restore(registry)
 bind=json.loads(registration);bind['schema']='report-shell-inputs-v1';(w/registry).write_text(json.dumps(bind));check('v1-cannot-enlarge-scope',new,2,'invalid report shell registration');restore(registry)
 (w/registry).write_bytes(orig_reg);check('declaration-rollback-alone',new,2,primary);restore(registry)
 for f in (registry,profile):
  data=json.loads((w/sc).read_bytes());sel=data['producer_scopes']['lean-report'];next(i for i in sel['include'] if i['pattern']==f)['optional']=True
  (w/sc).write_text(json.dumps(data));check('optional-'+Path(f).name,new,2,'Lean project requires literal input '+f);restore(sc)
 foreign='tools/scripts/lib/resource-observation-lib.sh';git('rm','-q',foreign);check('other-required-consumer',new,2,foreign);restore(foreign)
 (w/sb).write_bytes(orig_sreg);check('old-planner-new-schema',old,2,'additional_scripts');(w/registry).write_bytes(orig_reg);check('rollback-planner',old,2,primary)
 restore(*known);check('rollback-with-physical',old,0,ref=prior)
finally:
 change=git('diff','--name-only','HEAD').splitlines()
 if change:git('restore','--source=HEAD','--staged','--worktree','--',*change)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,archive=sha(archive.read_bytes()),additional_scripts=len(known),members=len(members)),indent=2)+'\n')
