"""Run the original released Fourier evidence and corruption tests on the two documented source checkouts."""
from pathlib import Path
import hashlib,json,os,re,subprocess,sys,xml.etree.ElementTree as ET
host=Path.cwd();tmp=Path(os.environ['RUNNER_TEMP']);out=tmp/'fourier';out.mkdir()
head,mode=sys.argv[1:]
def git(path,*args):return subprocess.check_output(['git','-C',path,*args],text=True).strip()
assert git(host,'rev-parse','HEAD')==head and not (host/'tools').exists()
pin=json.loads((host/'Meta/tools-release.json').read_bytes());(host/'Meta/tools-release.json').unlink()
section,=re.findall(r'(?ms)^### Test the full managed solution\n(.*?)(?=^### )',(host/'docs/CONTRIBUTING.md').read_text())
code,=re.findall(r'(?ms)^\x60\x60\x60sh\n(.*?)\n\x60\x60\x60$',section)
assert ('trureturing-reg-workspace prepare' in code)==(mode=='prepared')
(out/'commands.sh').write_text(code+'\n')
prefix,tail=code.rsplit('  TEST_RESULTS_DIRECTORY=',1)
assert 'make -C "$solution_checkout/tools" test' in tail
where=out/'checkout'
with (out/'prepare.stdout').open('wb') as so,(out/'prepare.stderr').open('wb') as se:
 proc=subprocess.run(['bash','-c',prefix+'  printf "%s\\n" "$solution_checkout" > "$FOURIER_CHECKOUT_FILE"'],
                     env=dict(os.environ,FOURIER_CHECKOUT_FILE=str(where),TMPDIR=str(tmp)),stdout=so,stderr=se)
assert proc.returncode==0, (out/'prepare.stderr').read_text()[-3500:]
fixture=Path(where.read_text().strip());assert git(fixture,'rev-parse','HEAD')==head
assert git(fixture,'rev-parse','FETCH_HEAD^{commit}')==pin['source_sha']
tree=git(fixture,'rev-parse',pin['source_sha']+':tools')
assert git(fixture,'write-tree','--prefix=tools/')==tree
method='StrataLint.DeclaredTemplate.Tests.FourierBridgeSourceEvidenceTests.original_passes_production_materials_join_and_rejects_corruption'
project='tools/tests/StrataLint.DeclaredTemplate.Tests/StrataLint.DeclaredTemplate.Tests.csproj'
argv=['make','-C',str(fixture/'tools'),'test','TEST_PROJECT='+str(fixture/project),'TEST_FILTER=FullyQualifiedName='+method]
with (out/'test.stdout').open('wb') as so,(out/'test.stderr').open('wb') as se:
 import signal
 from timeout_diagnostics import record
 proc=subprocess.Popen(argv,cwd=fixture,env=dict(os.environ,TEST_RESULTS_DIRECTORY=str(out/'results')),stdout=so,stderr=se,start_new_session=True)
 try:
  proc.wait(timeout=10800)
 except subprocess.TimeoutExpired:
  record(out,proc.pid)
  os.killpg(proc.pid,signal.SIGKILL)
  proc.wait()
  (out/'timeout.json').write_text(json.dumps({'head':head,'source':pin['source_sha'],'seconds':10800,'exit':proc.returncode})+'\n')
  raise
rows={}
for path in (out/'results').rglob('*.trx'):
 for x in ET.parse(path).findall('.//{*}UnitTestResult'):
  assert x.get('testId') not in rows
  rows[x.get('testId')]=dict(outcome=x.get('outcome'),name=x.get('testName'),output=x.findtext('./{*}Output/{*}StdOut'))
facts=dict(head=head,mode=mode,tree=tree,source=pin['source_sha'],guide=hashlib.sha256((host/'docs/CONTRIBUTING.md').read_bytes()).hexdigest(),exit=proc.returncode,rows=rows)
(out/'result.json').write_text(json.dumps(facts,indent=2)+'\n')
assert set(rows)=={'0cbcf59a-aea2-bc54-49e0-f8f39b3f759d','6ad3dce5-a869-6457-9de3-6d0d97235237'}
