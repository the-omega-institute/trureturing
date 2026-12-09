from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import xml.etree.ElementTree as ET

def sha(data):return hashlib.sha256(data).hexdigest()
host=Path.cwd()
lane,state=sys.argv[1:];tool='a4b786b87b060cb343994d1c74aa6561a4416ef9'
heads={'fixed':'13f452f0dc319d121e751a80446840bf3ee03e5f','ordinary':'780a0667dd08f5c8c192a3aac162200c3af08b9a'}
baseline={'fixed':'2135d2cca4cccfeaee8f9901f84974b74722714e','ordinary':'e05d9a3e5a36391bab83f69dbb7e416fd0dd58ea'}
assert state in ('current','rollback','restored')
out=Path(os.environ['RUNNER_TEMP'])/'native-fixture-output';out.mkdir()
revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert revision==heads[lane]
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
assert pin['source_sha']==baseline[lane]
subprocess.run([sys.executable,'.github/scripts/install-tools.py','--archive-only'],check=True)
helper='tools/lean-inspector/tests/test_native_support.py'
path=host/helper
old=path.read_bytes()
def blob(rev):
    return subprocess.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json',
        'repos/the-omega-institute/trureturing-tools/contents/'+helper+'?ref='+rev])
assert old==blob(pin['source_sha'])
new=blob(tool);assert old!=new
path.write_bytes(new)
if state in ('rollback','restored'):path.write_bytes(old)
if state=='restored':path.write_bytes(new)
assert path.read_bytes()==(old if state=='rollback' else new)
method='StrataLint.Lean.Tests.InspectorNativeModuleCacheTests.ModuleBindingScope'
project=host/'tools/tests/StrataLint.Lean.Tests/StrataLint.Lean.Tests.csproj'
results=out/'results';results.mkdir()
argv=['make','-C','tools','test','TEST_PROJECT='+str(project),'TEST_FILTER=FullyQualifiedName='+method]
with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
    proc=subprocess.run(argv,stdout=stdout,stderr=stderr,
                        env=os.environ|{'TEST_RESULTS_DIRECTORY':str(results)},timeout=16200)
rows={}
for member in results.rglob('*.trx'):
    for row in ET.parse(member).findall('.//{*}UnitTestResult'):
        key=row.attrib['testId'];assert key not in rows
        rows[key]={'name':row.attrib['testName'],'outcome':row.attrib['outcome'],'duration':row.attrib.get('duration'),
                   'message':row.findtext('./{*}Output/{*}ErrorInfo/{*}Message') or ''}
fact={'lane':lane,'phase':state,'host':revision,'pin':pin,'tools_pr_head':tool,'old':sha(old),'new':sha(new),
      'selected':sha(path.read_bytes()),'command':argv,'exit':proc.returncode,'tests':rows}
(out/'result.json').write_text(json.dumps(fact,indent=2)+'\n')
print(lane,state,proc.returncode,[(k,v['name'],v['outcome']) for k,v in rows.items()])
