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
reg='Meta/ReportProducers/report-shell-inputs.json';profile='Meta/frozen-workspace/mise.toml'
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs';lock='Meta/tools-release.json';sc='lean-report-inputs.json'
new_bin=where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe');installed=new_bin.parent.parent/'tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll'
rt=where('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
workspace=where('Meta/frozen-workspace','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent;assert workspace!=rt
registration=(w/reg).read_bytes();git('checkout','--quiet','--detach',base);prior=(w/reg).read_bytes()
assert where('Meta/local-gate','http:trureturing-scribe-lean-inputs','trureturing-scribe')==new_bin and registration!=prior
inputs=json.loads((fixture/'source-files.json').read_bytes());known=sorted(inputs);primary=c['first'];assert primary in known
assert sha(archive.read_bytes())==c['archive']==json.loads((w/lock).read_bytes())['sha256']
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
 git('commit','-qm','Replay the original registered workflow script inputs')
 for name in known:
  f=w/name;assert inputs[name]=={'sha256':sha(f.read_bytes()),'mode':'100755' if f.stat().st_mode&0o100 else '100644'}
 value=(w/blue).read_bytes();(w/blue).write_bytes(value+b'\n')
 original=check('original-physical',installed,0);expected={name:check('original-path-'+str(i),installed,0,path=name) for i,name in enumerate(known)}
 assert all(len(plan['targets'])==18 for plan in expected.values())
 git('rm','-q','--',*known);check('old-missing',installed,2,primary);restore(*known,blue)
 (w/reg).write_bytes(registration);git('add','--',reg);git('commit','-qm','Select the independently installed component in the report binding')
 (w/blue).write_bytes(value+b'\n');check('candidate-physical',installed,0,ref=original)
 git('rm','-q','--',*known);check('candidate-without-originals',installed,0,ref=original);check('normal-launcher',new_bin,0,ref=original)
 for i,name in enumerate(known):check('candidate-path-'+str(i),installed,0,path=name,ref=expected[name])
 assert len(check('declaration-edit',installed,0,path=reg)['targets'])==18
 for name in known:
  data=json.loads((w/sc).read_bytes());s=data['producer_scopes']['lean-report'];item=next(v for v in s['include'] if v['pattern']==name)
  item['optional']=True;(w/sc).write_text(json.dumps(data));check('optional-'+str(known.index(name)),installed,2,'expected a unique required report shell input');restore(sc)
  s['include'].remove(item);(w/sc).write_text(json.dumps(data));check('omitted-'+str(known.index(name)),installed,2,'additional report script requires a native literal input');restore(sc)
 temp=out/'altered-workspace';shutil.copytree(workspace,temp)
 try:
  for i,name in enumerate(known):
   target=temp/name;original_bytes=target.read_bytes();mode=target.stat().st_mode;target.unlink();check('missing-asset-'+str(i),installed,2,Path(name).name,shell=temp)
   target.write_bytes(original_bytes+b'\n');target.chmod(mode);check('wrong-content-'+str(i),installed,2,'report shell input checksum does not match',shell=temp)
   target.write_bytes(original_bytes);target.chmod(mode^0o100);check('wrong-mode-'+str(i),installed,2,'report shell input checksum does not match',shell=temp);target.chmod(mode)
 finally:shutil.rmtree(temp)
 if c.get('after'):
  next_file=c['after'];git('rm','-q',next_file);check('unrelated-missing-input',installed,2,next_file);restore(next_file)
 (w/reg).write_bytes(prior);check('rollback-declaration',installed,2,primary)
 restore(*known);check('rollback-physical',installed,0,ref=original)
finally:
 change=git('diff','--name-only','HEAD').splitlines()
 if change:git('restore','--source=HEAD','--staged','--worktree','--',*change)
 git('checkout','--quiet','--detach',head)
 for path,saved in reversed(moved):saved.rename(path)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,head=head,archive=sha(archive.read_bytes()),component_files=len(known),members=len(members)),indent=2)+'\n')
