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
preflight=os.environ.get('SCRIBE_INSPECTOR_MODULE_PREFLIGHT')
pin='.config/mise/conf.d/compiled-judge-runtime.toml'
sb='Meta/ReportProducers/scribe-published-inputs.json';sc='lean-report-inputs.json'
registry='Meta/ReportProducers/inspector-planning-sources.json';owner='Meta/ReportProducers/inspector-report-inputs.json'
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs';lock='Meta/tools-release.json'
dll='tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
profile='Meta/frozen-workspace/mise.toml';workspace=where('Meta/frozen-workspace','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
def runtime():return where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
if preflight:
 d=Path(preflight);new_bin=d.parent/'source-producer/bin/trureturing-scribe';new=d.parent/'source-producer'/dll
 new_sreg=(d/'scribe-published-inputs.json').read_bytes();registration=(d/'inspector-planning-sources.json').read_bytes()
 new_pin=(d/'compiled-judge-runtime.toml').read_bytes();origpin=(w/pin).read_bytes()
 try:(w/pin).write_bytes(new_pin);rt=runtime()
 finally:(w/pin).write_bytes(origpin)
else:
 new_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');new=new_bin.parent.parent/dll
 new_sreg=(w/sb).read_bytes();registration=(w/registry).read_bytes();new_pin=(w/pin).read_bytes();rt=runtime()
git('checkout','--quiet','--detach',base);oldrt=runtime();assert oldrt!=rt and workspace not in (oldrt,rt)
old_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');old=old_bin.parent.parent/dll;assert old!=new
inputs=json.loads((fixture/'source-files.json').read_bytes());known=sorted(inputs);primary='tools/lean-inspector-interface/**/*.lean';direct='tools/lean-inspector/LeanInformationAudit/RawArtifacts.lean'
assert len(known)==143 and direct in known
orig_sreg=(w/sb).read_bytes();assert sha(archive.read_bytes())==json.loads((w/lock).read_bytes())['sha256']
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
 git('commit','-qm','Replay the historical Inspector module and interface graph')
 for name in known:
  original=w/name;mode='100755' if original.stat().st_mode&0o100 else '100644'
  assert inputs[name]=={'sha256':sha(original.read_bytes()),'mode':mode}
 value=(w/blue).read_bytes();(w/blue).write_bytes(value+b'\n')
 prior=check('original-physical',old,0,root=oldrt);answers={f:check('original-module-'+str(i),old,0,path=f,root=oldrt) for i,f in enumerate(known)}
 assert 'DependencyReadoutMain' in answers[direct]['programs']
 core='tools/lean-inspector-interface/LeanInformationAuditInterface/Contract/Core.lean';assert core in answers
 git('rm','-q','--',*known);check('old-without-modules',old,2,primary,root=oldrt)
 (w/sb).write_bytes(new_sreg);check('unregistered-planner',new,2,primary,root=oldrt);restore(*known,blue,sb)
 (w/registry).write_bytes(registration);(w/sb).write_bytes(new_sreg);(w/pin).write_bytes(new_pin)
 text=(w/sc).read_text();needle='        {"pattern": "'+owner+'", "optional": false},\n';assert text.count(needle)==1
 (w/sc).write_text(text.replace(needle,needle+needle.replace(owner,registry)));git('add','--',sb,sc,registry,pin);git('commit','-qm','Register the authentic installed Inspector planning graph')
 (w/blue).write_bytes(value+b'\n');check('new-physical',new,0,ref=prior)
 git('rm','-q','--',*known);check('new-without-modules',new,0,ref=prior);check('normal-launcher',new_bin,0,ref=prior)
 for i,name in enumerate(known):check('installed-module-'+str(i),new,0,path=name,ref=answers[name])
 for name in [registry,pin]:assert len(check('invalidate-'+Path(name).name,new,0,path=name)['targets'])==18
 check('previous-compiler-runtime',new,2,'inspector-planning-files.txt',root=oldrt)
 override='tools/lean-inspector/DependencyReadoutMain.lean';restore(override)
 (w/override).write_text('import Sample.LocalModule\n')
 output=check('physical-module-wins',new,0,path='tools/lean-inspector/Sample/LocalModule.lean');assert 'DependencyReadoutMain' in output['programs']
 removed=check('physical-reverse-edge-removed',new,0,path=direct);assert 'DependencyReadoutMain' not in removed['programs'];git('rm','-q','-f','--',override)
 temp=out/'changed-runtime';shutil.copytree(rt,temp)
 try:
  for i,name in enumerate([core,override]):
   f=temp/name;raw=f.read_bytes();mode=f.stat().st_mode;f.unlink();check('absent-module-'+str(i),new,2,Path(name).name,root=temp)
   f.write_bytes(raw+b'\n');f.chmod(mode);check('altered-module-'+str(i),new,2,'inspector module checksum does not match',root=temp)
   f.write_bytes(raw);f.chmod(mode^0o100);check('module-mode-'+str(i),new,2,'inspector module checksum does not match',root=temp);f.chmod(mode)
  listing=temp/'inspector-planning-files.txt';raw=listing.read_bytes();listing.write_bytes(raw+b'\n');check('altered-manifest',new,2,'planning source manifest checksum does not match',root=temp)
  for label,txt,diag in [('duplicates',direct+'\n'+direct+'\n','invalid planning source manifest'),('outer','tools/scripts/report/foreign.lean\n','differs from its source scope'),('lake','tools/lean-inspector/.lake/Module.lean\n','differs from its source scope')]:
   listing.write_text(txt);bind=json.loads(registration);bind['manifest_sha256']=sha(listing.read_bytes());(w/registry).write_text(json.dumps(bind));check(label,new,2,diag,root=temp);restore(registry)
 finally:shutil.rmtree(temp)
 for role,pattern in [('inspector','tools/lean-inspector/**/*.lean'),('interface',primary)]:
  for kind in ('optional','dropped','duplicate','excluded'):
   data=json.loads((w/sc).read_bytes());sel=data['inspector_sources'];entry=next(x for x in sel['include'] if x['pattern']==pattern)
   if kind=='optional':entry['optional']=not entry['optional']
   elif kind=='dropped':sel['include'].remove(entry)
   elif kind=='duplicate':sel['include'].append(entry)
   else:sel['exclude'].append(direct if role=='inspector' else core)
   (w/sc).write_text(json.dumps(data));check(role+'-'+kind,new,2,'differs from its source scope' if kind=='excluded' else 'require their original scope');restore(sc)
 data=json.loads((w/sc).read_bytes());data['inspector_sources']['exclude']=[];(w/sc).write_text(json.dumps(data));check('missing-lake-exclusion',new,2,'differs from its source scope');restore(sc)
 data=json.loads((w/sc).read_bytes());data['producer_scopes']['lean-report']['include'].append({'pattern':primary,'optional':False});(w/sc).write_text(json.dumps(data));check('unrelated-scope-cannot-use-interface',new,2,primary);restore(sc)
 (w/sb).write_bytes(orig_sreg);check('rollback-planner',old,2,primary,root=oldrt)
 restore(*known);check('rollback-physical',old,0,root=oldrt,ref=prior)
finally:
 change=git('diff','--name-only','HEAD').splitlines()
 if change:git('restore','--source=HEAD','--staged','--worktree','--',*change)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,archive=sha(archive.read_bytes()),module_files=len(known),members=len(members)),indent=2)+'\n')
