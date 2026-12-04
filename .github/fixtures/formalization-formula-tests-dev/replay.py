"""Exercise both registered Scribe test projects and the public Make emitter through its selected pin."""
from pathlib import Path
import hashlib,json,os,platform,shutil,subprocess,tarfile,tomllib,xml.etree.ElementTree as ET
host=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'managed-build-results';out.mkdir(exist_ok=True)
refs=json.loads(os.environ['FORMULA_REFS']);project=Path('tools/tests/StrataLint.Scribe.Tests/StrataLint.Scribe.Tests.csproj')
test=project.parent/'FormulaTests.cs';expected='9ef20234b5cbc7fe8b42e1004f1cdf43a3491198d48fcca083aaeba4c8c1665d'
env=os.environ|dict(DOTNET_CLI_UI_LANGUAGE='en',MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_ACTIVATE_AGGRESSIVE='1')
def read(*args,cwd=host):return subprocess.check_output(args,cwd=cwd,env=env,text=True).strip()
def switch(ref):read('git','switch','--quiet','--detach',ref)
def run(label,args,cwd=host,extra=None):
 with (out/(label+'.log')).open('wb') as f:
  return subprocess.run(args,cwd=cwd,env=env|(extra or {}),stdout=f,stderr=subprocess.STDOUT).returncode
def digest(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def suite(label,where,historical=False,extra=()):
 cmd=['dotnet','test',str(project),'-c','Release','--logger','trx;LogFileName='+label+'.trx','--results-directory',str(out),*extra]
 assert run(label+'-restore',['dotnet','restore',str(project),'--locked-mode'],where)==0
 rc=run(label,cmd+['--no-restore'],where)
 path=out/(label+'.trx');assert path.is_file(),(label,rc)
 results=ET.parse(path).findall('.//{*}UnitTestResult')
 return dict(exit=rc,passed=sorted(x.attrib['testName'] for x in results if x.attrib['outcome']=='Passed'),failed=sorted(x.attrib['testName'] for x in results if x.attrib['outcome']=='Failed'))
def installed_copy(label,directory,dest,pin):
 archive=out.parent/(label+'-original-archive.tar.gz')
 subprocess.run(['curl','-fsSL',pin['url'],'-o',str(archive)],check=True)
 assert 'sha256:'+digest(archive)==pin['checksum']
 verified={}
 with tarfile.open(archive) as tar:
  for member in tar:
   parts=Path(member.name).parts[1:]
   if not parts or member.isdir():continue
   name=Path(*parts);src=directory/name;target=dest/name;target.parent.mkdir(parents=True,exist_ok=True)
   if member.issym():
    assert src.is_symlink() and os.readlink(src)==member.linkname
    target.symlink_to(member.linkname);verified[str(name)]=['symlink',member.linkname];continue
   assert member.isfile() and src.is_file() and not src.is_symlink(),member.name
   data=tar.extractfile(member).read()
   h=hashlib.sha256(data).hexdigest();assert digest(src)==h and bool(member.mode & 0o111)==bool(src.stat().st_mode & 0o111),name
   shutil.copy2(src,target);verified[str(name)]=[h,bool(member.mode & 0o111)]
 return verified
switch(refs['base']);assert not Path('tools').exists()
assert run('historical-install',['make','install-tools'])==0
pin=json.loads(Path('Meta/tools-release.json').read_bytes());assert digest(Path('build/tools-releases',pin['sha256']+'.tar.gz'))==pin['sha256']
assert digest(test)==expected
assert run('historical-build',['make','-C','tools','dotnet','DOTNET_PROJECT='+str(project)])==0
hist=suite('historical-formulas',host,True,['--no-build','--filter','FullyQualifiedName~StrataLint.Scribe.Tests.FormulaTests.'])
assert hist['exit']==0 and len(hist['passed'])==32 and not hist['failed']
# The installer owns these fresh, ignored directories on this disposable hosted checkout.
histtools=out.parent/'historical-installed-tools';Path('tools').rename(histtools)
histarchives=out.parent/'historical-installed-archives';Path('build/tools-releases').rename(histarchives)
results={};inventory_rows={}
for label in ['original','candidate','rollback']:
 ref=refs['retired'][label];switch(ref)
 assert not any(Path(x).exists() for x in ['tools','build/tools-releases','Meta/tools-release.json'])
 assert run(label+'-install',['mise','-C','Meta/scribe-emit','install','http:trureturing-scribe'])==0
 root=Path(read('mise','-C','Meta/scribe-emit','where','http:trureturing-scribe'))
 # Test the immutable installed archive through a fresh working copy on each pass.
 dest=out.parent/('formula-source-'+label);dest.mkdir()
 profile=tomllib.loads(Path('Meta/scribe-emit/mise.toml').read_text())['tools']['http:trureturing-scribe']
 current=installed_copy(label,root,dest,profile)
 if label=='candidate':
  added={str(test)};modified={'.chrono-harness/FILEMAP.json'}
  assert set(current)-original.keys()==added and not original.keys()-set(current)
  assert {p for p in original if original[p]!=current[p]}==modified and current[str(test)][0]==expected
 elif label=='original':original=current
 else:assert current==original
 inventory_rows[label]=len(current)
 obs=suite(label+'-suite',dest);assert obs['exit']==0 and not obs['failed']
 if label=='candidate':assert len(obs['passed'])==62 and sorted(set(obs['passed'])-set(results['original']['suite']['passed']))==hist['passed']
 else:assert len(obs['passed'])==30
 logs={}
 for kind,contents in [('empty',b''),('readme',b'README.md\0'),('missing',None)]:
  paths=out/(label+'-'+kind+'.paths');paths.write_bytes(contents) if contents is not None else None
  plan=read('make','-n','emit')
  assert 'Meta/scribe-emit' in plan and 'trureturing-scribe emit' in plan
  key=label+'-make-'+kind;rc=run(key,['make','emit','BASE='+ref,'PATHS='+str(paths)])
  assert rc==2,(key,rc)
  text=(out/(key+'.log')).read_text(errors='replace')
  diagnostic='scribe: PATHS must be a readable regular file' if kind=='missing' else 'scribe: Lean input scope is empty'
  assert diagnostic in text,(key,text[-1400:])
  logs[kind]=dict(exit=rc,diagnostic=diagnostic)
 assert not Path('tools').exists() and not Path('build/tools-releases').exists() and not Path('Meta/tools-release.json').exists()
 results[label]=dict(suite=obs,make=logs,ref=ref,pin=tomllib.loads(Path('Meta/scribe-emit/mise.toml').read_text())['tools']['http:trureturing-scribe'])
assert results['original']['suite']==results['rollback']['suite'] and results['original']['make']==results['candidate']['make']==results['rollback']['make']
(out/'results.json').write_text(json.dumps(dict(base=refs['base'],head=refs['head'],platform=platform.system(),historical_source=pin,historical_suite=hist,inventory=inventory_rows,results=results),indent=2)+'\n')
