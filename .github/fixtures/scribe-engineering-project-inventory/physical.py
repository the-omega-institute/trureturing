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
preflight=os.environ.get('SCRIBE_PROJECT_INVENTORY_PREFLIGHT')
pin='.config/mise/conf.d/compiled-judge-runtime.toml'
sb='Meta/ReportProducers/scribe-published-inputs.json';sc='lean-report-inputs.json'
registry='Meta/ReportProducers/engineering-project-inventory.json';owner='Meta/ReportProducers/inspector-planning-sources.json'
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs';lock='Meta/tools-release.json'
dll='tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
profile='Meta/frozen-workspace/mise.toml';workspace=where('Meta/frozen-workspace','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
def runtime():return where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
if preflight:
 d=Path(preflight);product=d.parent/'engineering-project-inventory/consumer';new_bin=product/'bin/trureturing-scribe';new=product/dll
 new_sreg=(d/'scribe-published-inputs.json').read_bytes();registration=(d/'engineering-project-inventory.json').read_bytes()
 new_pin=(d/'compiled-judge-runtime.toml').read_bytes();origpin=(w/pin).read_bytes()
 try:(w/pin).write_bytes(new_pin);rt=runtime()
 finally:(w/pin).write_bytes(origpin)
else:
 new_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');new=new_bin.parent.parent/dll
 new_sreg=(w/sb).read_bytes();registration=(w/registry).read_bytes();new_pin=(w/pin).read_bytes();rt=runtime()
git('checkout','--quiet','--detach',base);oldrt=runtime();assert oldrt!=rt and workspace not in (oldrt,rt)
old_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');old=old_bin.parent.parent/dll;assert old!=new
inputs=json.loads((fixture/'source-files.json').read_bytes());known=sorted(inputs);cli='tools/StrataLint.Cli/StrataLint.Cli.csproj'
primary='registered engineering project is absent: '+cli
assert len(known)==54 and cli in inputs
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
 git('commit','-qm','Replay the original 54 engineering project identities')
 for name in known:
  original=w/name;mode='100755' if original.stat().st_mode&0o100 else '100644'
  assert inputs[name]=={'sha256':sha(original.read_bytes()),'mode':mode}
 value=(w/blue).read_bytes();(w/blue).write_bytes(value+b'\n')
 prior=check('original-physical',old,0,root=oldrt);answers={f:check('original-project-'+str(i),old,0,path=f,root=oldrt) for i,f in enumerate(known)}
 cross={}
 if not preflight:
  for label,source in [
   ('reader','tools/StrataLint.Scribe/Projection/StatementProjectionReconciliation.cs'),
   ('analyzer','tools/Architecture/BannedSymbols.Guid.txt'),
   ('engine-lock','tools/StrataLint.Engine/packages.lock.json'),
   ('inspector','tools/lean-inspector/LeanInformationAudit/RawArtifacts.lean'),
   ('interface','tools/lean-inspector-interface/LeanInformationAuditInterface/Contract/Core.lean'),
   ('report-pair','tools/scripts/lean-report-pair.sh'),
   ('report-selector','tools/scripts/report/lean-report-selection.py')]:
   assert (w/source).is_file(),source
   cross[label]=(source,check('original-combined-'+label,old,0,path=source,root=oldrt))
 git('rm','-q','--',*known);check('old-without-projects',old,2,primary,root=oldrt)
 (w/sb).write_bytes(new_sreg);check('unregistered-planner',new,2,primary,root=oldrt);restore(*known,blue,sb)
 (w/registry).write_bytes(registration);(w/sb).write_bytes(new_sreg);(w/pin).write_bytes(new_pin)
 text=(w/sc).read_text();needle='        {"pattern": "'+owner+'", "optional": false},\n';assert text.count(needle)==1
 (w/sc).write_text(text.replace(needle,needle+needle.replace(owner,registry)));git('add','--',sb,sc,registry,pin);git('commit','-qm','Register the original published engineering inventory')
 (w/blue).write_bytes(value+b'\n');check('new-physical',new,0,ref=prior)
 git('rm','-q','--',*known);check('new-without-projects',new,0,ref=prior);check('normal-launcher',new_bin,0,ref=prior)
 for i,name in enumerate(known):check('installed-project-'+str(i),new,0,path=name,ref=answers[name])
 scribe='tools/StrataLint.Scribe/StrataLint.Scribe.csproj';test='tools/tests/StrataLint.Scribe.Tests/StrataLint.Scribe.Tests.csproj'
 assert len(answers[scribe]['targets'])>len(answers[test]['targets']),(answers[scribe],answers[test])
 for name in [registry,pin]:assert check('invalidate-'+Path(name).name,new,0,path=name)['targets']==answers[scribe]['targets']
 check('previous-compiler-runtime',new,2,'engineering-project-files.txt',root=oldrt)
 restore(cli);(w/cli).write_text('<Project><!-- working tree edit --></Project>\n');check('edited-physical-project',new,0,path=cli,ref=answers[cli]);git('rm','-q','-f','--',cli)
 temp=out/'changed-runtime';shutil.copytree(rt,temp)
 try:
  listing=temp/'engineering-project-files.txt';raw=listing.read_bytes();lines=raw.decode().splitlines()
  assert len(lines)==54 and [s.split('\t')[2] for s in lines]==known
  for row in lines:
   mode,digest,path=row.split('\t');assert inputs[path]==dict(mode=mode,sha256=digest)
  listing.unlink();check('missing-list',new,2,'engineering-project-files.txt',root=temp);listing.write_bytes(raw+b'\n')
  check('altered-listing',new,2,'engineering project inventory checksum does not match',root=temp)
  first=lines[0];mode,digest,name=first.split('\t');assert name==cli
  extra='tools/zzz/additional.csproj'
  for label,rows_in,diag in [
   ('duplicate-row',[first,*lines],'invalid engineering project identity'),
   ('unsorted-rows',[lines[1],first,*lines[2:]],'invalid engineering project identity'),
   ('nonproject',[first.replace(cli,'tools/File.lean'),*lines[1:]],'invalid engineering project identity'),
   ('wrong-mode',[first.replace(mode,'120000',1),*lines[1:]],'invalid engineering project identity'),
   ('malformed-hash',[first.replace(digest,'g'*64),*lines[1:]],'invalid engineering project identity'),
   ('omit-cli',lines[1:],primary),
   ('unregistered-project',[*lines,'100644\t'+digest+'\t'+extra],'unregistered engineering project: '+extra)]:
   listing.write_text('\n'.join(rows_in)+'\n');bind=json.loads(registration);bind['manifest_sha256']=sha(listing.read_bytes());(w/registry).write_text(json.dumps(bind));check(label,new,2,diag,root=temp);restore(registry)
 finally:shutil.rmtree(temp)
 native=json.loads((w/sc).read_bytes());native['producer_scopes']['lean-report']['include'].append({'pattern':cli,'optional':False})
 (w/sc).write_text(json.dumps(native));check('independent-literal-must-exist',new,2,'required registration has no files after exclusions: '+cli);restore(sc)
 bad=json.loads(registration);bad['schema']='unregistered-format';(w/registry).write_text(json.dumps(bad));check('invalid-registration',new,2,'invalid engineering project inventory registration');restore(registry)
 (w/sb).write_bytes(orig_sreg);check('rollback-planner',old,2,primary,root=oldrt)
 restore(*known);check('rollback-physical',old,0,root=oldrt,ref=prior)
 if not preflight:
  # Match the genuine native gate before combining previous material removals in one archived CLI comparison.
  gate=next(row for row in json.loads((out.parent/'local-gate/results.json' if (out.parent/'local-gate/results.json').exists() else out.parent/'gate/results.json').read_bytes()) if row['case']=='candidate-gate')
  if gate['lean_plan']['raw_exit']==0:
   restore(blue,sb);git('rm','-q','--pathspec-from-file='+str(out/'members'),'--pathspec-file-nul')
   git('commit','-qm','Replay the planner with no historical aggregate member, archive lock or extraction directory')
   assert not git('ls-files','tools') and not any((w/path).exists() for path in ['tools',lock,'build/tools-releases'])
   (w/blue).write_bytes(value+b'\n');check('bare-fourier',new_bin,0,ref=prior)
   for label,(source,expect) in cross.items():check('bare-combined-'+label,new,0,path=source,ref=expect)
   for i,name in enumerate(known):check('bare-project-'+str(i),new,0,path=name,ref=answers[name])
  else:
   assert primary not in gate['diagnostic'] and gate['diagnostic']
finally:
 change=git('diff','--name-only','HEAD').splitlines()
 if change:git('restore','--source=HEAD','--staged','--worktree','--',*change)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,archive=sha(archive.read_bytes()),project_files=len(known),members=len(members)),indent=2)+'\n')
