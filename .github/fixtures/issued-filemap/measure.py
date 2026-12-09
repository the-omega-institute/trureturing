"""Run the host's original FILEMAP entry points against the actual retirement and four one-binding controls."""
from pathlib import Path
import hashlib,json,os,platform,subprocess,tomllib

here=Path(__file__).resolve().parent
info=json.loads((here/'comparison.json').read_bytes())
host=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'originals';out.mkdir()
def sha(raw):return hashlib.sha256(raw).hexdigest()
def call(*args):return subprocess.check_output(args,text=True).strip()
def git(*args):return call('git',*args)
def save(file,record):(out/file).write_text(json.dumps(record,indent=2)+'\n')
def observations(case,args):
    p=subprocess.run(args,capture_output=True,timeout=1800)
    for kind,s in [('stdout',p.stdout),('stderr',p.stderr)]:(out/(case+'.'+kind)).write_bytes(s)
    assert p.returncode==2,(case,p.stdout[-700:],p.stderr[-1800:])
    empties=[]
    for line in (p.stdout+b'\n'+p.stderr).decode(errors='replace').splitlines():
        if line.startswith('FILEMAP-PATTERN-EMPTY '):empties.append(line.partition(' ')[2].partition(': ')[0])
    assert len(empties)==len(set(empties)) and empties
    record=dict(argv=args,exit=p.returncode,source=git('rev-parse','HEAD'),tree=git('rev-parse','HEAD^{tree}'),stdout=sha(p.stdout),stderr=sha(p.stderr),empty=sorted(empties))
    save(case+'.json',record)
    assert not any((host/n).exists() for n in ('tools','Meta/tools-release.json')) and not git('status','--porcelain')
    return record
binding=info['binding']
assert [git('rev-parse',name) for name in ('HEAD','HEAD^','HEAD^{tree}')]==[binding[key] for key in ('retired','base','tree')]
assert not git('ls-tree','-r','--name-only','HEAD','--','tools') and platform.machine()=='arm64'
profile='Meta/filemap-producer/mise.toml'
source=Path(profile).read_text()
keys=info['sets']
all_patterns=set(info['rows'])
baseline=observations('selected',['make','filemap-conform'])
original=set(baseline['empty'])
assert len(original)==466 and original.isdisjoint(all_patterns)
packages={}
for role,key,profile_dir in [('scribe','http:trureturing-scribe-filemap','Meta/filemap-producer'),('workspace','http:trureturing-compiled-judge-runtime','Meta/scoped-report-workspace')]:
    folder=Path(call('mise','-C',profile_dir,'where',key))
    assert folder.is_absolute() and not folder.is_relative_to(host)
    real={}
    for path,facts in info['members'].items():
        name=folder/path
        expected=facts['available'].get(role)
        if expected is None:
            assert not name.exists(),(role,path)
            continue
        assert name.is_file() and not name.is_symlink() and sha(name.read_bytes())==expected['sha256']
        assert ('100755' if name.stat().st_mode&0o111 else '100644')==expected['mode']
        real[path]=expected
    packages[role]=dict(path=str(folder),members=real)
save('installed.json',packages)
variants={}
for label,disabled in [(name,[name]) for name in keys]+[('ALL',list(keys))]:
    git('checkout','--quiet','--detach',binding['retired'])
    original_lines=source.splitlines(keepends=True)
    lines=[s for s in original_lines if not any(s.startswith(keys[name]['key']+' =') for name in disabled)]
    assert len(original_lines)-len(lines)==len(disabled)
    (host/profile).write_text(''.join(lines))
    git('add',profile)
    git('-c','user.name=Source qualification','-c','user.email=qualification@invalid','commit','-qm','Withdraw '+', '.join(disabled)+' from FILEMAP for qualification')
    assert git('diff','--name-only','HEAD^','HEAD')==profile and git('rev-parse','HEAD^')==binding['retired']
    result=observations(label,['make','filemap-conform'])
    present=set(result['empty'])
    expected={p for p,row in info['rows'].items() if set(row['sets'])<=set(disabled)}
    assert present==original|expected,(label,expected,present-original,original-present)
    variants[label]=dict(source=result['source'],tree=result['tree'],new=sorted(present-original),exit=result['exit'])
git('checkout','--quiet','--detach',binding['retired'])
assert git('rev-parse','HEAD^{tree}')==binding['tree']
restored=observations('restored',['make','ci-unit','UNIT=filemap'])
assert set(restored['empty'])==original
save('accepted.json',dict(binding=binding,controller=os.environ['GITHUB_SHA'],workflow=os.environ['GITHUB_WORKFLOW_SHA'],variants=variants,selected=baseline['stdout'],restored=restored['stdout'],files={k:len(q['members']) for k,q in packages.items()}))
