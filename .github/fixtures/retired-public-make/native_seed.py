from hashlib import sha256
from pathlib import Path
import json,os,subprocess
root = Path.cwd().resolve()
out = Path(os.environ['RUNNER_TEMP'])/'retirement-results'
plan = json.loads((out/'current-lean-plan.json').read_bytes())
binding = json.loads(os.environ['RETIREMENT_REFS'])
git = lambda *args: subprocess.check_output(['git',*args],text=True).strip()
assert git('rev-parse','HEAD') == binding['retired'] and git('rev-parse','HEAD^{tree}') == binding['tree']
assert not git('status','--porcelain') and not (root/'Meta/tools-release.json').exists()
targets = ['D5.S0.Conventions.TotalCode','Reg.Support.LegacyRelations.System']
assert set(targets) <= set(plan['targets'])
record = dict(source=binding, entries=targets, plan=sha256((out/'current-lean-plan.json').read_bytes()).hexdigest(),commands={})
assert record['plan'] == 'b5f992aa62af4cb177f97b76c1a113e9f195d01a2f684e38a1f6e024681ae1c7'
def save():
    (out/'native-seed.json').write_text(json.dumps(record,indent=2)+'\n')
def run(label,args):
    with (out/(label+'.log')).open('wb') as log:
        proc = subprocess.run(args,stdout=log,stderr=subprocess.STDOUT)
    data = (out/(label+'.log')).read_bytes()
    lines = data.decode(errors='replace').splitlines()
    record['commands'][label] = dict(argv=args,exit=proc.returncode,sha256=sha256(data).hexdigest(),
        first=lines[:6],last=lines[-12:],markers=[l for l in lines if 'compiler_seeded' in l or 'needs to be rebuilt' in l][:12])
    save()
    print(label,proc.returncode,flush=True)
    return proc.returncode
def inspect(stage):
    for target in targets:
        prefix = ['lake','-d','Reg'] if target.startswith('Reg.') else ['lake']
        run(stage+'-'+target,prefix+['build','--no-build','--rehash','+'+target])
    directory = [Path('.lake/build'),Path('.lake/build/reg')]
    record[stage+'_files'] = {}
    for build,target in zip(directory,targets,strict=True):
        suffix = Path(*target.split('.'))
        for extension in ['olean','ilean','trace']:
            file = build/'lib/lean'/suffix.with_suffix('.'+extension)
            if file.is_file() and not file.is_symlink():
                record[stage+'_files'][str(file)] = {'bytes':file.stat().st_size,'sha256':sha256(file.read_bytes()).hexdigest()}
    save()
inspect('before')
target_file = out/'representative-targets.txt'
target_file.write_text('\n'.join(targets)+'\n')
def which(profile, tool):
    return Path(subprocess.check_output(['mise','-q','-C',profile,'exec','http:'+tool,'--','which',tool],text=True).strip())
seed = which('Meta/benchmark-lake-seed','trureturing-compiler-publication')
workspace = which('Meta/scoped-report-workspace','trureturing-compiled-judge-runtime')
producer = workspace.parent/'managed/StrataLint.Lean.dll'
assert seed.is_file() and producer.is_file()
record['reader_blobs'] = {str(p):git('rev-parse','HEAD:'+str(p)) for p in [Path('Meta/benchmark-lake-seed/mise.toml'),Path('Meta/scoped-report-workspace/mise.toml')]}
code = run('registered-restore',[str(seed),'restore-lake-seed','--repository',str(root),'--targets-file',str(target_file),
    '--utility-reader',str(producer)])
inspect('after')
record['end_clean'] = not git('status','--porcelain')
save()
if code: raise SystemExit(code)
# Keep the Lake outputs warm while withdrawing only the report objects.
import shutil
state = root/'.lake/build/lean-inspector'
hold = Path(os.environ['RUNNER_TEMP'])/'withheld-report-state'
hold.mkdir()
record['reports'] = {}
os.environ.update(FULL_BUILD='0',LEAN_NUM_THREADS='1',STRATALINT_LEAN_PRODUCER_DLL=str(producer))
target_arg = 'LEAN_TARGETS='+' '.join(targets)
prepare = run('report-prepare',['make','lean-report-prepare',target_arg])
for mode in ('with-seed','without-seed'):
    if mode=='without-seed':
        for name in ('modules','judge-inputs','inputs','report-candidates','module-inputs.json','report-format'):
            f=state/name
            if f.exists():shutil.move(f,hold/name)
    folder=out/('report-'+mode)
    folder.mkdir()
    file=folder/'scoped-lean-report.json'
    log=folder/'logs'
    os.environ.update(LEAN_REPORT=str(file),STRATALINT_LEAN_REPORT_LOG_DIR=str(log))
    code=run('report-'+mode,['make','lean-report-scoped',target_arg])
    proof=dict(exit=code)
    for name in ('work.json','selected-modules.json'):
        f=log/name
        if f.is_file():
            datum=json.loads(f.read_bytes())
            if name=='work.json':
                proof['work']={k:v for k,v in datum.items() if k in (
                    'extracted_modules','compiled_modules','cached_modules','extracted_module_names','compiled_module_names','cached_module_names','reused_module_names')}
                proof['work_keys']=sorted(datum)
            else:
                proof['selected']=sorted(row['module'] for row in datum['modules'])
    proof['outputs']={candidate.name:sha256(candidate.read_bytes()).hexdigest() for candidate in folder.iterdir() if candidate.is_file()}
    record['reports'][mode]=proof
    save()
record['end_clean']=not git('status','--porcelain')
save()
raise SystemExit(prepare or next((v['exit'] for v in record['reports'].values() if v['exit']),0))
