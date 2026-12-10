from pathlib import Path
import json, os, runpy, subprocess, tempfile, sys
from xml.etree import ElementTree
host=Path.cwd()
tools=host.parent/'tools-source'
out=Path(os.environ['RUNNER_TEMP'])/'cache-contract-registrations'
out.mkdir()
temp=Path(tempfile.gettempdir())
os.environ['TMPDIR']=str(temp.resolve(strict=True))
os.environ['TEST_RESULTS_DIRECTORY']=str(out)
subprocess.run([sys.executable, tools/'.github/scripts/install-fixture.py',host],check=True)
for name in ('compiled_dependencies.py','test_compiled_dependencies.py'):
    assert not (host/'tools/scripts/agent/research_readouts'/name).exists()
subprocess.run(['mise','trust',host/'tools/consumer/compiled-dependencies'],check=True)
library=runpy.run_path(str(tools/'.github/scripts/test-suites.py'))
library['install_lean']()
subprocess.run(['make','--no-print-directory','-C','tools','compiled-dependencies-test'],check=True)
library['test_project']('StrataLint.Lean.Tests','--filter','FullyQualifiedName~.CompiledDependencyEntryTests.')
cases=[row for trx in out.rglob('*.trx') for row in ElementTree.parse(trx).findall('.//{*}UnitTestResult')]
expected={'ProductionEntryReadsValueUsersSeparatelyFromTypesAndImports','ProductionEntryNamesUnknownDeclarationWithoutAnExactCount'}
assert len(cases)==2 and {row.get('testName').rsplit('.',1)[-1] for row in cases}==expected
assert all(row.get('outcome')=='Passed' for row in cases)
(out/'verified.json').write_text(json.dumps({row.get('testName'):row.get('outcome') for row in cases}))
