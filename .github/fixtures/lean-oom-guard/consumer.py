from pathlib import Path
import hashlib,sys,json,os,shutil,subprocess,tarfile,tempfile,tomllib
host,out,fixture=(Path(p).resolve() for p in sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
plan=json.loads((fixture/'binding.json').read_bytes())
def sha(data):return hashlib.sha256(data).hexdigest()
assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()==plan['head']
assert (host/'AGENTS.md').resolve()==host/'CLAUDE.md'
guide=(host/'AGENTS.md').read_text()
command,=[x.split('\n```')[0] for x in guide.split('```sh\n')[1:] if x.startswith('test -f "$worktree/Meta/lean-oom-guard/mise.toml"')]
assert sha(command.encode())==plan['command']
profile=host/'Meta/lean-oom-guard/mise.toml'
oldprofile=profile.read_bytes()
assert sha(oldprofile)==plan['profile']
assert tomllib.loads(oldprofile.decode())['tools']['http:trureturing-compiled-judge-runtime']['version']==plan['release']['tag'].removeprefix('compiled-judge-runtime-v')
other={str(f):sha(f.read_bytes()) for f in (host/'Meta').rglob('mise.toml') if f!=profile}
pin=json.loads((host/'Meta/tools-release.json').read_bytes())
assert pin==plan['tools']
with tempfile.TemporaryDirectory(dir=out) as work:
    folder=Path(work)
    archive=folder/'archive'
    subprocess.run(['curl','--retry','2','-fLsS','-o',archive,'https://github.com/the-omega-institute/trureturing-tools/releases/download/'+pin['version']+'/trureturing-tools.tar.gz'],check=True)
    assert sha(archive.read_bytes())==pin['sha256']
    script=folder/'old.sh'
    with tarfile.open(archive) as t:script.write_bytes(t.extractfile('tools/scripts/agent/oom-guard.sh').read())
    original=sha(script.read_bytes())
    roots=['D5/S1/Recurrence/Parity/ExponentialImplicitParityPeriodThree.lean','D5/S0/Certificates/Games/VersionBOddCountUnderdetermines.lean']
    for name in roots:assert (host/name).is_file()
    proxy=folder/'make'
    proxy.write_text('#!'+sys.executable+'\n'+"""import sys,json,os
from pathlib import Path
argv=sys.argv[1:]
assert argv[:3]==['-C',os.environ['worktree'],'lean'] and len(argv)==4
assert argv[3].startswith('LEAN_TARGETS=D5/') and argv[3].endswith('.lean')
with open(os.environ['TRACE'],'a') as fp:print(json.dumps(argv),file=fp)
if argv[-1].endswith(os.environ['FAILED']):sys.exit(39)
if os.environ.get('DRY')=='1':
    os.execv('/usr/bin/make',['make','-n',*argv])
""")
    proxy.chmod(0o755)
    env={k:v for k,v in os.environ.items() if not k.endswith('TOKEN')}
    env.update(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_DATA_DIR=work+'/mise-data',MISE_STATE_DIR=work+'/mise-state',MISE_CACHE_DIR=work+'/mise-cache',MISE_CONFIG_DIR=work+'/mise-config',LC_ALL='C',FULL_BUILD='0',TRACE=work+'/trace',PATH=work+':'+os.environ['PATH'],worktree=str(host))
    def run(old,fail='none',dry=False):
        trace=folder/'trace'
        trace.write_text('')
        p=subprocess.run(['/bin/bash',script,host] if old else ['/bin/bash','-c',command],cwd=folder,env=env|dict(FAILED=fail,DRY='1' if dry else '0'),text=True,capture_output=True,timeout=240)
        calls=[json.loads(line)[-1] for line in trace.read_text().splitlines()]
        if p.returncode and 'OOM_GUARD' not in p.stderr and profile.exists():raise RuntimeError(p.stderr)
        return dict(exit=p.returncode,calls=calls,stdout=p.stdout,stderr=[s for s in p.stderr.splitlines() if 'OOM_GUARD' in s])
    cases={}
    for mask in range(4):
        for idx,root in enumerate(roots):
            p=host/root
            if mask&(1<<idx):p.parent.mkdir(parents=True,exist_ok=True);p.write_text('-- scoped build fixture\n')
            elif p.is_file():p.unlink()
        for i,fail in enumerate(['none',*roots]):
            result=run(False,fail)
            old=run(True,fail)
            assert result==old,(result,old)
            expected=[]
            for idx,root in enumerate(roots):
                if mask&(1<<idx):
                    expected.append('LEAN_TARGETS='+root)
                    if root==fail:break
            assert result['calls']==expected and result['exit']==int('LEAN_TARGETS='+fail in expected)
            cases[str(mask)+'-'+str(i)]=result
    subprocess.run(['git','-C',host,'restore','--source=HEAD','--',*roots],check=True)
    dry=run(False,dry=True)
    assert dry['exit']==0 and dry['calls']==cases['3-0']['calls'],dry
    assert all(r in dry['stdout'] for r in roots)
    assert 'lean-cache-run.sh --build' in dry['stdout'] or ' build D5/' in dry['stdout']
    (out/'scoped-make.txt').write_text(dry['stdout'])
    profile.unlink()
    withdrawn=run(False)
    assert withdrawn['exit']!=0 and withdrawn['calls']==[]
    rollback=run(True)
    assert rollback==cases['3-0']
    profile.write_bytes(oldprofile)
    restored=run(False)
    assert restored==rollback
    assert all(sha(Path(f).read_bytes())==s for f,s in other.items())
    assert not subprocess.check_output(['git','-C',host,'diff','--name-only','HEAD'])
    platform='macos-aarch64' if sys.platform=='darwin' else 'linux-aarch64'
    exe,=set(p.resolve() for p in (folder/'mise-data/installs').rglob('trureturing-compiled-judge-runtime') if p.is_file())
    assert sha(exe.read_bytes())==plan['release']['files'][platform]['binary']
    (out/'verified.json').write_text(json.dumps(dict(head=plan['head'],profile=plan['profile'],source=plan['release']['sha'],platform=platform,binary=sha(exe.read_bytes()),original=original,tools=pin['sha256'],other=len(other),cases=cases,withdrawn=withdrawn,rollback=rollback,restored=restored),indent=2)+'\n')
    print(platform,plan['head'],len(cases),len(other))
