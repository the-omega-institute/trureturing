from pathlib import Path
import hashlib,json,os,shutil,subprocess,sys,tarfile
fixture,w,out,archive=map(lambda s:Path(s).resolve(),sys.argv[1:]);out.mkdir(exist_ok=True)
c=json.loads((fixture/'host-candidate.json').read_bytes());base,head=c['base'],c['head']
proj='tools/StrataLint.Lean/StrataLint.Lean.csproj'
foreign='tools/StrataLint.Runtime/StrataLint.Runtime.csproj'
manifest='Meta/ReportProducers/lean-managed-project.json';sc='lean-report-inputs.json';pin='.config/mise/conf.d/compiled-judge-runtime.toml'
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs';sbin='http:trureturing-scribe-lean-inputs'
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_CEILING_PATHS=str(w.parent),MISE_ACTIVATE_AGGRESSIVE='1',DOTNET_CLI_USE_MSBUILD_SERVER='0',MSBUILDDISABLENODEREUSE='1',SCRIBE_DOTNET=str(Path(shutil.which('dotnet')).resolve()))
if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
def invoke(*args,**kw):return subprocess.run(args,cwd=w,env=env,**kw)
def cmd(*args):return invoke(*args,check=True,capture_output=True,text=True).stdout.strip()
def git(*args):return cmd('git',*args)
def path_tool(profile,tool,bin):
 return Path(cmd('mise','-q','-C',w/profile,'exec',tool,'--','/bin/sh','-c','command -v "$1"','sh',bin))
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
assert git('rev-parse','HEAD')==head and not git('status','--porcelain')
lock=json.loads((w/'Meta/tools-release.json').read_bytes());assert sha(archive)==lock['sha256']
rows=[];baseline={};moved=[]
def check(key,binary,code,path=blue,diagnostic='',ref=None,root=None):
 changes=out/'paths';changes.write_bytes(path.encode()+b'\0')
 child=dict(env)
 if root is not None:child['TRURETURING_LEAN_MANAGED_RUNTIME']=str(root)
 argv=[binary,'lean-inputs','--affected','--paths-from',changes,'--base','HEAD']
 if isinstance(binary,Path) and binary.suffix=='.dll':argv.insert(0,'dotnet')
 z=subprocess.run(argv,cwd=w,env=child,capture_output=True)
 (out/(key+'.stdout')).write_bytes(z.stdout);(out/(key+'.stderr')).write_bytes(z.stderr)
 assert z.returncode==code and diagnostic.encode() in z.stderr,(key,z.returncode,z.stderr[-1500:])
 result=json.loads(z.stdout) if code==0 else None
 if ref is not None:assert result==ref,(key,result,ref)
 rows.append(dict(case=key,status=code,targets=result['targets'] if result else None,diagnostic=diagnostic))
 print(key,code,flush=True);return result
try:
 for loc in [w/'tools',w/'build/tools-releases']:
  if loc.exists():
   parked=out/('saved-'+loc.name);assert not parked.exists();loc.rename(parked);moved.append((loc,parked))
 git('checkout','--quiet','--detach',base)
 old=path_tool('Meta/local-gate',sbin,'trureturing-scribe')
 git('checkout','--quiet','--detach',head)
 new=path_tool('Meta/local-gate',sbin,'trureturing-scribe')
 rt=path_tool('.','http:trureturing-compiled-judge-runtime','trureturing-compiled-judge-runtime').parent
 assert new!=old
 with tarfile.open(archive) as bundle:
  files=[m for m in bundle if m.isfile()]
  assert all(m.name.startswith('tools/') and '..' not in Path(m.name).parts for m in files)
  bundle.extractall(w,members=files,filter='data')
  names=out/'materialized.list';names.write_bytes(b''.join(m.name.encode()+b'\0' for m in files))
 git('add','-f','--pathspec-from-file='+str(names),'--pathspec-file-nul')
 git('rm','--','Meta/tools-release.json')
 content=(w/sc).read_text();lines=content.splitlines(keepends=True);removed=[line for line in lines if '"pattern": "Meta/tools-release.json"' in line];assert len(removed)==1
 (w/sc).write_text(content.replace(removed[0],''));git('add','--',sc)
 git('commit','-qm','Materialize the verified historical archive for the one-project comparison')
 actual_snapshot=git('rev-parse','HEAD');project_original=(w/proj).read_bytes()
 for f in c['files']:
  if f==sc or f==manifest:continue
  git('restore','--source='+base,'--staged','--worktree','--',f)
 git('rm','--',manifest);spec=json.loads((w/sc).read_bytes());includes=spec['producer_scopes']['lean-report']['include'];spec['producer_scopes']['lean-report']['include']=[x for x in includes if x['pattern'] not in (manifest,pin)]
 (w/sc).write_text(json.dumps(spec,indent=2)+'\n');git('add','--',sc);git('commit','-qm','Run the historical planner on the same physical inventory')
 initial=git('rev-parse','HEAD');b=w/blue;value=b.read_bytes();b.write_bytes(value+b'\n')
 prior=check('historical-project-present',old,0)
 git('rm','-q',proj);check('historical-project-absent',old,2,diagnostic='references absent input: '+proj)
 git('restore','--source=HEAD','--staged','--worktree','--',proj,blue);git('checkout','--quiet','--detach',actual_snapshot)
 b.write_bytes(value+b'\n');check('adopted-project-present',new,0,ref=prior)
 git('rm','-q',proj);check('adopted-project-absent',new,0,ref=prior)
 dll=new.parent.parent/'tools/StrataLint.Scribe/bin/Release/net10.0/StrataLint.Scribe.dll';assert dll.is_file()
 for path in (manifest,pin,proj):
  result=check('invalidation-'+Path(path).name,dll,0,path=path,root=rt)
  assert len(result['targets'])==18
 fake=out/'private-runtime';(fake/'managed').mkdir(parents=True,exist_ok=True)
 for f in ['provenance.json','managed/StrataLint.Lean.dll']:shutil.copy2(rt/f,fake/f)
 for label,f,error in [('provenance','provenance.json','Lean project provenance checksum does not match'),('assembly','managed/StrataLint.Lean.dll','Lean managed assembly does not match')]:
  target=fake/f;contents=target.read_bytes();target.write_bytes(contents+b'\n')
  try:check('mutated-'+label,dll,2,diagnostic=error,root=fake)
  finally:target.write_bytes(contents)
 check('missing-runtime',dll,2,diagnostic='missing installed Lean managed runtime',root='')
 entry=w/manifest;original=entry.read_bytes()
 try:
  provenance=fake/'provenance.json';data=json.loads(provenance.read_bytes());data['managed_project']=foreign;provenance.write_text(json.dumps(data))
  bind=json.loads(original);bind['provenance_sha256']=sha(provenance);entry.write_text(json.dumps(bind))
  check('foreign-project',dll,2,diagnostic='does not identify the required Lean project',root=fake)
 finally:entry.write_bytes(original)
 git('rm','-q',foreign);check('missing-unrelated-project',dll,2,diagnostic=foreign,root=rt);git('restore','--source=HEAD','--staged','--worktree','--',foreign)
 spec=json.loads((w/sc).read_bytes());next(i for i in spec['producer_scopes']['lean-report']['include'] if i['pattern']==pin)['optional']=True;(w/sc).write_text(json.dumps(spec))
 check('optional-runtime-pin',dll,2,diagnostic='Lean project requires literal input '+pin,root=rt)
 git('restore','--source=HEAD','--staged','--worktree','--',sc,proj,blue);git('checkout','--quiet','--detach',initial)
 b.write_bytes(value+b'\n');git('rm','-q',proj);check('rollback-removes-origin',old,2,diagnostic='references absent input: '+proj)
 git('restore','--source=HEAD','--staged','--worktree','--',proj);check('rollback-restores-project',old,0,ref=prior)
finally:
 paths=git('diff','--name-only','HEAD').splitlines()
 if paths:git('restore','--source=HEAD','--staged','--worktree','--',*paths)
 git('checkout','--quiet','--detach',head)
 for loc,parked in reversed(moved):parked.rename(loc)
 assert not git('status','--porcelain')
(out/'results.json').write_text(json.dumps(dict(rows=rows,project_sha256=hashlib.sha256(project_original).hexdigest(),archive=lock['sha256'],members=len(files)),indent=2)+'\n')
