"""Replay the original WorktreeContract selection with the installed CLI."""
from pathlib import Path
from xml.etree import ElementTree
import hashlib, json, os, shutil, subprocess
temp=Path(os.environ['RUNNER_TEMP'])
out=temp/'cache-contract-registrations'
out.mkdir()
work=temp/'detached-worktree-project'
work.mkdir()
host=Path.cwd()
producer=host.parent/'tools-source'
def rev(repo):
    return subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip()
assert rev(host)=='85857ce8e90e3141aac4f78b7af74303c9209a1c'
assert rev(producer)=='aea1520ced1949579786b235abc2c198e70d3e0c'
owner='StrataLint.WorktreeContract.Tests'
assemblies=work/'package/assemblies'
subprocess.run(['dotnet','build',producer/f'tools/tests/{owner}/{owner}.csproj','-c','Release',
                '-p:RestoreLockedMode=true','-p:SatelliteResourceLanguages=en','-p:UseAppHost=true',f'-p:OutDir={assemblies}/','-nr:false'],cwd=producer,check=True)
def run(label,expression=None):
    folder=out/label;folder.mkdir()
    argv=['dotnet','vstest',assemblies/(owner+'.dll'),f'--ResultsDirectory:{folder}','--Logger:trx;LogFileName=project.trx']
    if expression:argv+=['--TestCaseFilter:'+expression]
    with (folder/'console').open('wb') as stream:
        command=subprocess.run(argv,cwd=host,stdout=stream,stderr=subprocess.STDOUT,timeout=900)
    doc=ElementTree.parse(folder/'project.trx')
    definitions={row.get('id'):Path(row.find('{*}TestMethod').get('codeBase')) for row in doc.findall('.//{*}UnitTest')}
    rows={}
    for row in doc.findall('.//{*}UnitTestResult'):
        key=row.get('testId')
        assert key not in rows and definitions[key]==assemblies/(owner+'.dll')
        rows[key]={'name':row.get('testName'),'outcome':row.get('outcome'),'message':row.findtext('.//{*}Message','')}
    result=dict(exit=command.returncode,tests=rows)
    (folder/'measured.json').write_text(json.dumps(result,indent=2)+'\n')
    return result
import tarfile, platform
from collections import Counter
config=host.parent/'controls/.github/fixtures/cache-contract-registrations'
settings=json.loads((config/'worktree-inputs.json').read_bytes())
system={'Linux':'linux-aarch64','Darwin':'macos-aarch64'}[platform.system()]
pin=settings['release']
archive=work/('trureturing-admission-'+system+'.tar.gz')
subprocess.run(['gh','release','download',pin['tag'],'-R','the-omega-institute/trureturing-harness-ci','--pattern',archive.name,'--dir',work],check=True)
with archive.open('rb') as f: assert hashlib.file_digest(f,'sha256').hexdigest()==pin['files'][archive.name]
expanded=work/'issued'
with tarfile.open(archive) as issued:
    for member in issued:
        if member.name.startswith('managed/'): issued.extract(member,expanded,filter='data')
cli=expanded/'managed/StrataLint.dll'
assert cli.is_file()
inputs=work/'fixture inputs'
def material(path,source):
    dst=inputs/path
    dst.parent.mkdir(exist_ok=True,parents=True)
    shutil.copy2(source/path,dst)
for path in ('Makefile','lean-toolchain','lake-manifest.json','Reg/lakefile.toml','Reg/lake-manifest.json','lean-report-inputs.json'):
    material(path,host)
for path in ('tools/Makefile','tools/lean-inspector-reg/lakefile.toml','tools/lean-inspector-reg/lake-manifest.json','tools/scripts/agent/land.sh','tools/scripts/host-cleanup.py','tools/scripts/worktree-init.sh','tools/scripts/clean-lanes.sh','tools/scripts/maintenance_log.py'):
    material(path,producer)
# The fixture imports these six lifecycle modules from the same Tools revision as the CLI.
for name in ("worktree_agent_state", "worktree_maintenance", "worktree_pool", "worktree_preservation", "worktree_protocol", "worktree_publication"):
    material("tools/scripts/worktree/"+name+".py", producer)
for name in ("stale_lifecycle_cases", "agent_state_cases", "agent_state_entrance_cases"):
    material(f"tools/tests/{owner}/Fixtures/"+name+".py",producer)
# Use the published inspector and report inputs when staging the original disposable Make checkout.
with tarfile.open(archive) as issued:
    locks = {"scripts/worktree/" + name + ".py" for name in
             ("lean_cache", "lean_cache_release", "lean_cache_release_io", "lean_cache_topology")}
    for entry in issued:
        prefix="project-tests/cache/tools/"
        if entry.isfile() and (entry.name.startswith((prefix+"scripts/report/",prefix+"lean-inspector/"))
                               or entry.name.removeprefix(prefix) in locks and entry.name.startswith(prefix)):
            target=inputs/"tools"/entry.name.removeprefix(prefix)
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(issued.extractfile(entry).read())
            target.chmod(entry.mode & 0o777)
os.environ.update(TRURETURING_WORKTREE_TEST_INPUTS=str(inputs),TRURETURING_WORKTREE_TEST_CLI=str(cli))
full=run('issued-cli')
expected=settings['history'][system]
assert {k:v[0] for k,v in expected.items()}=={k:v['name'] for k,v in full['tests'].items()},full
assert full['exit']==int(any(v['outcome']=='Failed' for v in full['tests'].values()))
key='66e5a28f-c7e5-1628-9837-398dfd837822'
case=expected[key][0]
selected=run('selected','DisplayName~test_stale_reuse_is_immediate')
assert selected['exit']==0 and set(selected['tests'])=={key} and selected['tests'][key]['outcome']=='Passed'
diff={key:[row[1],full['tests'][key]['outcome']] for key,row in expected.items() if row[1]!=full['tests'][key]['outcome']}
assert not diff, diff
toolchain=inputs/"lean-toolchain"
backup=toolchain.read_bytes()
try:
    toolchain.unlink()
    broken=run("missing-toolchain","DisplayName~test_stale_reuse_is_immediate")
    assert broken["exit"]==1 and set(broken["tests"])=={key}
    assert broken["tests"][key]["outcome"]=="Failed" and "lean-toolchain" in broken["tests"][key]["message"],broken
finally:
    toolchain.write_bytes(backup)
assert run("restored-toolchain","DisplayName~test_stale_reuse_is_immediate")==selected
(out/'measured.json').write_text(json.dumps(dict(host=rev(host),source=rev(producer),release=pin['tag'],cli=hashlib.sha256(cli.read_bytes()).hexdigest(),original=dict(Counter(r[1] for r in expected.values())),installed=dict(Counter(r['outcome'] for r in full['tests'].values())),delta=diff,selected=key),indent=2)+'\n')
