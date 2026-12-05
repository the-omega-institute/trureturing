"""Read one real report through the protected current action with each host selection."""
from pathlib import Path
import hashlib,io,json,os,platform,shutil,subprocess,sys,tarfile,zipfile

root=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';out.mkdir(exist_ok=True)
c=json.loads(os.environ['REPORT_RESTORE_REFS']);env=os.environ.copy();env.pop('PYTHONPATH',None);env.update(GITHUB_EVENT_NAME='pull_request',GITHUB_JOB='current',INPUT_OPERATION='restore',STRATALINT_CACHE_WRITES='false');rows={}
selected='D5.S0.Conventions.TotalCode';selection=out/'selection.json';bad=out/'invalid.json';selection.write_text(json.dumps({'roots':[selected],'members':[selected]}));bad.write_text(json.dumps({'roots':[selected],'members':[]}))
def switch(ref):
 subprocess.run(['git','switch','--quiet','--detach',ref],check=True);assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==ref
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def observe(label,file=selection):
 cfg=(root/'.github/workflows/ci-current.yml').read_text().split('      - id: report_cache\n',1)[1].split('      - name: Restore published compiler',1)[0];assert '          operation: restore\n' in cfg
 facts=out/(label+'-facts.json');child=env|{'INPUT_REPORT-SELECTION':str(file),'STRATALINT_REPORT_FACT_SELECTION':str(facts)}
 if '          report-runtime-profile: Meta/pr-report-restore\n' in cfg:child['INPUT_REPORT-RUNTIME-PROFILE']='Meta/pr-report-restore'
 p=subprocess.run(['node','.github/actions/lean-report-cache/run.mjs'],env=child,capture_output=True,timeout=600);(out/(label+'.out')).write_bytes(p.stdout);(out/(label+'.err')).write_bytes(p.stderr);last=p.stdout.splitlines();stats=json.loads(last[-1]) if last and last[-1].startswith(b'{') else None
 row={'code':p.returncode,'stats':stats,'facts':sha(facts) if facts.exists() else None,'stdout':sha(out/(label+'.out')),'stderr':sha(out/(label+'.err'))};rows[label]=row;(out/'results.json').write_text(json.dumps({'platform':platform.system(),'refs':c,'rows':rows},indent=2)+'\n');return row,p.stderr
seed = json.loads('''{
  "source": "e015441d7304fe591360813953ce241eccc0a1c5",
  "module": "D5.S0.Conventions.TotalCode",
  "index": {
    "digest": "sha256:28fb455c94512d5947342527cf71b6df5e361c6f28114ff8fe858574b7225ef9",
    "id": 835516026,
    "name": "index.json",
    "size": 16304185,
    "url": "https://github.com/the-omega-institute/trureturing/releases/download/lean-modules-e015441d7304fe591360813953ce241eccc0a1c5-report/index.json"
  },
  "group": "D5.S0",
  "asset": {
    "artifact_kind": "report",
    "asset": "v4.35.0-D5.S0.tar.gz-report",
    "bytes": 3311366,
    "fingerprint": "85938e69e94fe72e9326ebcd3d85d92d6df71fda817582d5a9e7f34e9496c2a0",
    "key": "v4.35.0-D5.S0.tar.gz-report",
    "sha256": "840a44899a9a21047f428ac282615387c694f76a13ece27179da922073da31eb",
    "version": "lean-modules-db69b29a8508b44fc51b3addff8b83ff2c1b3c53-report"
  },
  "files": {
    "lean-inspector/modules/D5.S0.Conventions.TotalCode.zip": "7aea4741bb93a539e9152151d0405ff1f8702cd979b9800c236e9ad505ea0ec4",
    "lean-inspector/modules/D5.S0.Conventions.TotalCode.zip.hash": "d6b3b6dff106ee9e94f4664f40cf7e36c9a3445778b13262b08ec02fb9170952",
    "lean-inspector/modules/D5.S0.Conventions.TotalCode.zip.trace": "9c7e19e8cbd1153dabe11f1f9d44aa4490513d8741a2adf696372ab5aee35dfd"
  }
}
''')
archive = out.parent / 'protected-report-control.tar.gz'
source = seed['asset']
subprocess.run(['gh', 'release', 'download', source['version'], '-R', 'the-omega-institute/trureturing',
                '-p', source['asset'], '-O', archive], check=True)
assert archive.stat().st_size == source['bytes'] and sha(archive) == source['sha256']
files = {}
with tarfile.open(archive) as payload:
    for name, expected in seed['files'].items():
        member = payload.getmember(name)
        assert member.isfile()
        data = payload.extractfile(member).read()
        assert hashlib.sha256(data).hexdigest() == expected
        files[name] = data
        if name.endswith('.zip'):
            with zipfile.ZipFile(io.BytesIO(data)) as report:
                record = json.loads(report.read('raw-lean-report.json'))
                assert [m['module'] for m in record['modules']] == [selected]
(out/'warm-source.json').write_text(json.dumps(seed, indent=2)+'\n')

def healthy(row, errors):
    assert row['code'] == 0 and row['stats']['requested'] == 1 and row['stats']['report_roots'] == 1
    assert row['facts'] and b'Early report ' not in errors and b'Report inputs unavailable' not in errors

def warm(label):
    for name, data in files.items():
        path = root / '.lake/build' / name
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            assert path.read_bytes() == data
        else:
            path.write_bytes(data)
    row, err = observe(label)
    healthy(row, err)
    assert row['stats']['already_present'] == 1 and row['stats']['missed'] == 0
    for name, data in files.items():
        path = root / '.lake/build' / name
        assert path.read_bytes() == data
        path.unlink()
    return row

def utility(label, retired):
    path = root/'tools/scripts/worktree'
    child = env.copy()
    if retired:
        executable = subprocess.check_output(['mise', '-C', 'Meta/pr-report-restore', 'which',
             'trureturing-compiled-judge-runtime','--tool','http:trureturing-compiled-judge-runtime'], env=child, text=True).strip()
        package = Path(executable).resolve().parent
        path = package/'pr-report-readers'
        child['STRATALINT_LEAN_PRODUCER_DLL'] = str(package/'managed/StrataLint.Lean.dll')
    else:
        child.pop('STRATALINT_LEAN_PRODUCER_DLL', None)
    module = 'D5.S0.Automata.FernauRystsovShortestResetPrefix'
    command = """
import json,sys
from pathlib import Path
root=Path.cwd()
sys.path[:0]=[sys.argv[1],str(root/'tools/scripts/worktree'),str(root/'tools/lean-inspector'),str(root/'.github/scripts')]
import lean_generation_facets
scope={}
rows=lean_generation_facets.utility_inputs(root,[sys.argv[2]],scope_inputs=scope)
assert Path(lean_generation_facets.__file__).parent==Path(sys.argv[1])
print(json.dumps(dict(rows=rows,scope=scope),sort_keys=True))
"""
    actual = subprocess.run([sys.executable,'-I','-B','-c',command,path,module],env=child,capture_output=True)
    (out/(label+'-utility.err')).write_bytes(actual.stderr)
    (out/(label+'-utility.json')).write_bytes(actual.stdout)
    actual.check_returncode()
    v=json.loads(actual.stdout);key=module.replace('.', '/')+'.lean'
    assert v['rows'][key]['claimModule']==module and v['scope'][key]
    return hashlib.sha256(actual.stdout).hexdigest()

def return_to_aggregate(label, *, retired, baseline=None, baseline_warm=None):
    workflow = root / '.github/workflows/ci-current.yml'
    before = workflow.read_bytes()
    line = b'          report-runtime-profile: Meta/pr-report-restore\n'
    assert before.count(line) == 1
    previous = subprocess.check_output(['git', 'show', c['base'] + ':.github/workflows/ci-current.yml'])
    rollback = before.replace(line, b'')
    assert rollback == previous
    pin = root / c['profile']
    original_pin = sha(pin)
    workflow.write_bytes(rollback)
    try:
        assert subprocess.check_output(['git', 'diff', '--numstat', '--', '.github/workflows/ci-current.yml'],
                                      text=True).strip() == '0\t1\t.github/workflows/ci-current.yml'
        outcome, error = observe(label)
        if retired:
            assert outcome['code'] == 1 and b'lean_artifact_inventory' in error
        else:
            healthy(outcome, error)
            assert (outcome['stats'], outcome['facts']) == (baseline['stats'], baseline['facts'])
            positive = warm(label + '-preloaded')
            assert (positive['stats'], positive['facts']) == (baseline_warm['stats'], baseline_warm['facts'])
            invalid, error = observe(label + '-invalid', bad)
            assert invalid['code'] == 1 and b'invalid PR Report selection' in error
        assert sha(pin) == original_pin
        return dict(before=hashlib.sha256(before).hexdigest(), rollback=hashlib.sha256(rollback).hexdigest(),
                    pin=original_pin, changed='.github/workflows/ci-current.yml', added=0, removed=1)
    finally:
        workflow.write_bytes(before)


switch(c['cold']['historical']);assert not (root/'tools').exists()
with (out/'dependencies.log').open('wb') as log:
 subprocess.run(['mise','-C','Meta/elan-cache-key','exec','http:trureturing-dependency-cache','--','/usr/bin/env','-C',root,'trureturing-dependency-cache','restore','--repository',root,'--dependency-key','','--dependency-outcome','skipped'],check=True,stdout=log,stderr=subprocess.STDOUT);subprocess.run(['lake','-d','Reg','env','true'],check=True,stdout=log,stderr=subprocess.STDOUT)
switch(c['cold']['candidate'])
reverted = return_to_aggregate('cold-declaration-return', retired=True)
if c.get('declaration_only'):
    switch(c['refs']['historical'])
    subprocess.run(['python3', '-I', '-B', '.github/scripts/install-tools.py'], check=True)
    baseline, err = observe('historical')
    healthy(baseline, err)
    baseline_warm = warm('historical-preloaded')
    switch(c['refs']['candidate'])
    result = return_to_aggregate('declaration-return', retired=False, baseline=baseline, baseline_warm=baseline_warm)
    assert reverted == result
    (out/'proof.json').write_text(json.dumps(dict(source=c['source'], head=c['head'], platform=platform.system(),
                                   declaration_return=result, rows=rows, warm_source=seed), indent=2) + '\n')
    raise SystemExit
switch(c['cold']['historical'])
row,error=observe('cold-original');assert row['code']==1 and b'lean_artifact_inventory' in error
switch(c['cold']['rollback']);row,error=observe('pin-rollback');assert row['code']==1 and b'Usage: trureturing-compiled-judge-runtime' in error
switch(c['cold']['candidate']);row,error=observe('invalid-cold',bad);assert row['code']==1 and b'invalid PR Report selection' in error
cold,err=observe('cold-candidate');healthy(cold,err)
assert (cold['stats']['restored'] or cold['stats']['fact_hits'] or b'"family":"legacy-facet"' in (out/'cold-candidate.out').read_bytes())
cold_utility=utility('cold',True)
cold_warm=warm('cold-preloaded')
assert not (root/'tools/.release-sha256').exists() and not list((root/'build/tools-releases').glob('*.tar.gz'))
(root/'tools').rename(out.parent/'selected-report-pinned-workspace')
switch(c['refs']['historical']);subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py'],check=True)
old,error=observe('historical');healthy(old,error)
assert (old['stats'],old['facts'])==(cold['stats'],cold['facts'])
assert (old['stats']['restored'] or old['stats']['fact_hits'] or b'"family":"legacy-facet"' in (out/'historical.out').read_bytes())
assert utility('historical',False)==cold_utility
historical_warm=warm('historical-preloaded')
assert (historical_warm['stats'],historical_warm['facts'])==(cold_warm['stats'],cold_warm['facts'])
row,error=observe('invalid-historical',bad);assert row['code']==1 and b'invalid PR Report selection' in error
switch(c['refs']['candidate']);replayed,error=observe('historical-candidate');healthy(replayed,error)
assert (replayed['stats'],replayed['facts'])==(old['stats'],old['facts'])
result = return_to_aggregate('declaration-return', retired=False, baseline=old, baseline_warm=historical_warm)
assert reverted == result
(out/'proof.json').write_text(json.dumps({'source':c['source'],'head':c['head'],'platform':platform.system(),
    'utility':cold_utility,'warm_source':seed,'declaration_return':result,'rows':rows},indent=2)+'\n')
