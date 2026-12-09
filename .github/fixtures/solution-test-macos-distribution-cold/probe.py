"""Distinguish installing the pinned binary from merely selecting a common temporary directory."""
from pathlib import Path
from zipfile import ZipFile
import hashlib
import json
import os
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

root=Path.cwd()
mode,head=sys.argv[1:]
assert mode in ('cold','pinned') and subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==head
tmp=Path(os.environ['RUNNER_TEMP'])
out=tmp/'distribution-control'
out.mkdir()
common=tmp/'solution-qualification-checkouts'
common.mkdir()
os.environ['TMPDIR']=str(common)
if mode=='pinned':
    from distribution import prepare
    prepare(root,out)
pin=json.loads((root/'Meta/tools-release.json').read_bytes())
assert pin['source_sha']=='2135d2cca4cccfeaee8f9901f84974b74722714e'
(root/'Meta/tools-release.json').unlink()
guide=(root/'docs/CONTRIBUTING.md').read_text()
section,=re.findall(r'(?ms)^### Test the full managed solution\n(.*?)(?=^### )',guide)
command,=re.findall(r'(?ms)^\x60\x60\x60sh\n(.*?)\n\x60\x60\x60$',section)
assert 'reg-workspace prepare' in command and command.endswith('make -C "$solution_checkout/tools" test')
method='StrataLint.Lean.Tests.InspectorNativeModuleCacheTests.ModuleBindingScope'
project='tools/tests/StrataLint.Lean.Tests/StrataLint.Lean.Tests.csproj'
target=command+' "TEST_PROJECT=$solution_checkout/'+project+'" TEST_FILTER=FullyQualifiedName='+method
(out/'command.sh').write_text(target+'\n')
with (out/'stdout').open('wb') as stdout,(out/'stderr').open('wb') as stderr:
    p=subprocess.run(['bash','-c',target],env=os.environ|{'TEST_RESULTS_DIRECTORY':str(out/'results')},stdout=stdout,stderr=stderr,timeout=2700)
trx,=(out/'results').rglob('*.trx')
row,=ET.parse(trx).findall('.//{*}UnitTestResult')
assert row.attrib['testId']=='3f353923-9d3e-66cb-6141-e9598257e105' and row.attrib['testName']==method
message=row.findtext('./{*}Output/{*}ErrorInfo/{*}Message') or ''
stage=('missing-program' if "couldn't exec process" in message else 'distribution-error' if 'E_DISTRIBUTION:' in message else 'other')
report={'mode':mode,'head':head,'source':pin['source_sha'],'project':project,'test':method,'id':row.attrib['testId'],
        'exit':p.returncode,'outcome':row.attrib['outcome'],'stage':stage,'message':message,
        'trx':str(trx.relative_to(out)),'trx_sha256':hashlib.sha256(trx.read_bytes()).hexdigest(),
        'temp':str(common),'command_sha256':hashlib.sha256(target.encode()).hexdigest()}
(out/'result.json').write_text(json.dumps(report,indent=2)+'\n')
print(mode,report['outcome'],report['exit'],stage)
