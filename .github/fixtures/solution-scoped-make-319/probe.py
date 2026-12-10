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
tool=scope['release']['source_sha']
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
# Install the previously measured support fixture, then select the two changed test files.
import tarfile

def blob(rev, name):
    route = "repos/the-omega-institute/trureturing-tools/contents/" + name + "?ref=" + rev
    return subprocess.check_output(["gh", "api", "-H", "Accept: application/vnd.github.raw+json", route])

prior = scope["baseline"]
archive = out.parent / "tools-314.tar.gz"
subprocess.run(["gh", "release", "download", prior["version"], "-R", "the-omega-institute/trureturing-tools",
                "-p", "trureturing-tools.tar.gz", "-O", archive], check=True)
with archive.open("rb") as stream:
    assert hashlib.file_digest(stream, "sha256").hexdigest() == prior["sha256"]
observed = {}
with tarfile.open(archive) as package:
    helper = Path(scope["helper"])
    support = package.extractfile(str(helper)).read()
    assert sha(support) == scope["helper_digest"]
    helper.write_bytes(support)
    for name, expected in scope["files"].items():
        path = Path(name)
        assert sha(path.read_bytes()) == expected["installed"]
        old = package.extractfile(name).read()
        new = blob(scope["candidate"], name)
        assert sha(old) == expected["old"] and sha(new) == expected["new"]
        path.write_bytes(new)
        if state in ("rollback", "restored"):
            path.write_bytes(old)
        if state == "restored":
            path.write_bytes(new)
        selected = sha(path.read_bytes())
        assert selected == expected["old" if state == "rollback" else "new"]
        observed[name] = dict(expected, selected=selected)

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
fact = dict(lane=lane, phase=state, host=revision, pin=pin, source=scope['candidate'],
            baseline=scope['baseline'], helper=sha(Path(scope['helper']).read_bytes()), files=observed,
            command=argv, exit=proc.returncode, tests=rows)
(out/'result.json').write_text(json.dumps(fact,indent=2)+'\n')
print(lane,state,proc.returncode,[(k,v['name'],v['outcome']) for k,v in rows.items()])

history = scope['cases']
assert all(rows.get(k, {}).get('name') == name for k, name in history.items())
extra = set(rows) - set(history)
if state == 'rollback':
    assert not extra
else:
    assert len(extra) == 1
    assert 'test_native_default_make_publishes_requested_report'[:45] in rows[extra.pop()]['name']
