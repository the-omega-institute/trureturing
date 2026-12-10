from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import xml.etree.ElementTree as ET

def sha(data):return hashlib.sha256(data).hexdigest()
host=Path.cwd()
scope=json.loads(Path(__file__).with_name('scope.json').read_bytes())
lane,state=sys.argv[1:]
assert lane=='ordinary'
tool=scope['source']
heads={lane:scope['host']}
baseline={lane:scope['archive']['source_sha']}
assert state in ('current','rollback','restored')
out=Path(os.environ['RUNNER_TEMP'])/'native-fixture-output';out.mkdir()
revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert revision==heads[lane]
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
assert pin['source_sha']==baseline[lane]
assert pin==scope['archive']
subprocess.run(['make','install-tools'],check=True)
assert (host/'tools/.release-sha256').read_text().strip()==pin['sha256']
helper='tools/lean-inspector/tests/test_native_support.py'
path=host/helper
old=path.read_bytes()
def blob(rev):
    return subprocess.check_output(['gh','api','-H','Accept: application/vnd.github.raw+json',
        'repos/the-omega-institute/trureturing-tools/contents/'+helper+'?ref='+rev])
assert old==blob(pin['source_sha'])
installed=sha(old)
old=blob(scope['release']['source_sha'])
assert sha(old)==scope['fixture_sha256'] and sha(old)!=installed
new=blob(tool)
assert sha(new)==scope['candidate_digest'] and old!=new
path.write_bytes(new)
if state in ('rollback','restored'):path.write_bytes(old)
if state=='restored':path.write_bytes(new)
assert path.read_bytes()==(old if state=='rollback' else new)
method=scope['method']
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
fact={'lane':lane,'phase':state,'host':revision,'pin':pin,'tools_pr_head':tool,'installed':installed,'old':sha(old),'new':sha(new),
      'selected':sha(path.read_bytes()),'command':argv,'exit':proc.returncode,'tests':rows}
(out/'result.json').write_text(json.dumps(fact,indent=2)+'\n')
print(lane,state,proc.returncode,[(k,v['name'],v['outcome']) for k,v in rows.items()])

assert {k:r['name'] for k,r in rows.items()} == scope['cases'], 'different scoped test inventory'
