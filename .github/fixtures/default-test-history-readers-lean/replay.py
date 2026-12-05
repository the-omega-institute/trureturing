"""Compare each released consumer rollback on a real, registered historical pin."""
from pathlib import Path
import hashlib,json,os,shutil,subprocess,tomllib
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
c=json.loads(os.environ['HISTORY_REFS'])
host=Path.cwd()
known='60ffeac5f6841f74cec1e671e00bf5af70bf539f'
def run(*args,env=None):return subprocess.check_output(args,text=True,env=env).strip()
def git(*args):return run('git',*args)
pin=json.loads(git('show',known+':Meta/tools-release.json'));digest=pin['sha256']
archive=host/'build/tools-releases'/(digest+'.tar.gz')
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'MISE_ACTIVATE_AGGRESSIVE':'1','SCRIBE_DOTNET':shutil.which('dotnet')}
def executable(folder,tool,program):
 return run('mise','-q','-C','Meta/'+folder,'exec',tool,'--','/usr/bin/which',program,env=env)
rows={}
for name,rev in [('candidate',c['retired']),('scribe',c['original']),('admission',c['rollback'])]:
    git('switch','--quiet','--detach',rev)
    archive.unlink(missing_ok=True)
    runner=executable('local-test-history','http:trureturing-ci-check','trureturing-ci-check')
    scribe=executable('ci-unit-definition','http:trureturing-scribe-lean-inputs','trureturing-scribe')
    admission=executable('current-admission','http:trureturing-admission','trureturing-admission')
    result=subprocess.run([runner,'prefetch-test-history',known,scribe],env=env|{'TRURETURING_ADMISSION':admission},capture_output=True)
    (out/(name+'.stdout')).write_bytes(result.stdout);(out/(name+'.stderr')).write_bytes(result.stderr)
    expected='installed-inventories' if name=='candidate' else 'fetch-archive'
    version=lambda path,tool:tomllib.loads(Path(path).read_text())['tools'][tool]['version']
    observed=dict(revision=rev,base=known,exit=result.returncode,marker=result.stdout.decode().strip(),archive=hashlib.sha256(archive.read_bytes()).hexdigest() if archive.exists() else None,scribe=version('Meta/ci-unit-definition/mise.toml','http:trureturing-scribe-lean-inputs'),admission=version('Meta/current-admission/mise.toml','http:trureturing-admission'))
    rows[name]=observed
    (out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
    assert result.returncode==0 and observed['marker']==f'CI_TEST_HISTORY {expected} {digest}'
    assert observed['archive']==(None if name=='candidate' else digest)
