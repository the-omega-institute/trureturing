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
assert sha256(json.dumps({k:plan[k] for k in ('targets','programs')},sort_keys=True,separators=(',',':')).encode()).hexdigest() == '45a24af63b5ca9cf53fa47937fba8f6c142fa859b5fbd9eef16e28041b14aab3'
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
target_file = out/'compiler-targets.txt'
record['scope_sha256'] = sha256(target_file.read_bytes()).hexdigest()
record['scope_modules'] = len(set(target_file.read_text().split()))
assert set(plan['targets']) <= set(target_file.read_text().split())
def which(profile, tool):
    return Path(subprocess.check_output(['mise','-q','-C',profile,'exec','http:'+tool,'--','which',tool],text=True).strip())
seed = which('Meta/benchmark-lake-seed','trureturing-compiler-publication')
workspace = which('Meta/scoped-report-workspace','trureturing-compiled-judge-runtime')
producer = workspace.parent/'managed/StrataLint.Lean.dll'
assert seed.is_file() and producer.is_file()
record['reader_blobs'] = {str(p):git('rev-parse','HEAD:'+str(p)) for p in [Path('Meta/benchmark-lake-seed/mise.toml'),Path('Meta/scoped-report-workspace/mise.toml')]}
assert os.environ['STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS']=='7200'
code = run('registered-restore',[str(seed),'restore-lake-seed','--repository',str(root),'--targets-file',str(target_file),
    '--utility-reader',str(producer),'--version','lean-modules-6a2ebb0c34c5aba7aa89d6c2702fcc80610fa343'])
inspect('after')
record['end_clean'] = not git('status','--porcelain')
save()
raise SystemExit(code)
