"""Compare the Fourier gate's actual source prerequisite on a checkout without aggregate tools."""
from pathlib import Path
import hashlib, json, os, subprocess, tempfile

host=Path.cwd()
out=Path(os.environ['ADMISSION_RESULTS']).resolve()
out.mkdir(parents=True,exist_ok=True)
refs={key:os.environ['ADMISSION_'+key.upper()] for key in ('base','head','rollback')}
blue='Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs'
def git(*args,**kw):return subprocess.check_output(['git',*args],**kw).decode().strip()
def without_aggregate(sha):
    with tempfile.TemporaryDirectory(dir=out) as t:
        env=os.environ|{'GIT_INDEX_FILE':t+'/index'}
        git('read-tree',sha,env=env)
        git('update-index','--force-remove','--','Meta/tools-release.json',env=env)
        root=git('write-tree',env=env)
    return git('commit-tree',root,'-p',sha,'-m','Exercise only the independent gate components')
def lines(raw,key):
    return [json.loads(v[len(key):]) for v in raw.splitlines() if v.startswith(key)]
def call(label,argv):
    proc=subprocess.run(argv,env=env,capture_output=True)
    for name,value in [('stdout',proc.stdout),('stderr',proc.stderr)]:
        (out/(label+'.'+name)).write_bytes(value)
    return proc
def one(rows,name):
    hits=[row for row in rows if row['check']==name]
    assert len(hits)==1,(name,hits)
    return hits[0]

env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),
                    MISE_ACTIVATE_AGGRESSIVE='1',DOTNET_EnableDiagnostics='0',MSBUILDDISABLENODEREUSE='1',
                    DOTNET_CLI_USE_MSBUILD_SERVER='0',STRATALINT_CACHE_WRITES='false')
for name in ('JUDGE_HIT','TRURETURING_SOURCE_ADMISSION','TRURETURING_ADMISSION','TRURETURING_SCRIBE_PROJECTION','CI_BASE'):
    env.pop(name,None)
assert git('diff','--name-only',refs['head'],refs['rollback'])=='Meta/local-gate/mise.toml'
previous=git('rev-parse','HEAD')
assert not git('status','--porcelain')
rows=[]
try:
    for mode,key in [('original','base'),('candidate','head'),('rollback','rollback')]:
        base=without_aggregate(refs[key])
        git('switch','--quiet','--detach',base)
        path=host/blue
        path.write_bytes(path.read_bytes()+b'\n')
        git('add','--',blue)
        git('commit','-qm','Select the Fourier Blueprint for the source prerequisite')
        assert git('diff','--name-only',base,'HEAD')==blue
        plan=call(mode+'-plan',['make','gate-plan','BASE='+base,'PURPOSE=pull-request'])
        selected,=lines(plan.stdout,b'CI_LOCAL ')
        assert plan.returncode==0 and selected['hits']['current'] and selected['source-delta'],plan.stderr[-600:]
        for absent in ('tools','Meta/tools-release.json','build/tools-releases'):
            assert not (host/absent).exists(),absent
        actual=call(mode+'-gate',['make','gate','BASE='+base,'PURPOSE=pull-request'])
        checks=lines(actual.stdout,b'CI_CHECK ')
        commands=lines(actual.stdout,b'CI_COMMAND ')
        source=one(checks,'source')
        restore=[row for row in checks if row['check']=='restore:judge']
        command=[row['argv'] for row in commands if row['check']=='source']
        if mode=='candidate':
            assert not restore and len(command)==1 and Path(command[0][0]).name=='trureturing-admission'
            assert command[0][1:]==['check-source','--current','--protected-base',base]
            assert source['raw_exit'] is not None
        else:
            assert len(restore)==1 and restore[0]['raw_exit']!=0 and source['status']=='blocked' and not command
        failures=[line.decode(errors='replace') for line in actual.stdout.splitlines()+actual.stderr.splitlines() if line.startswith(b'INFRASTRUCTURE_FAILURE ')]
        rows.append(dict(case=mode,head=git('rev-parse','HEAD'),base=base,exit=actual.returncode,source=source,
                         restore=restore,command=command,failures=failures,stdout_sha256=hashlib.sha256(actual.stdout).hexdigest()))
        print(mode,actual.returncode,source,failures,flush=True)
        assert not git('status','--porcelain')
        for absent in ('tools','Meta/tools-release.json','build/tools-releases'):
            assert not (host/absent).exists(),absent
finally:
    git('switch','--quiet','--detach',previous)
assert rows[0]['source']==rows[-1]['source'] and rows[0]['restore']==rows[-1]['restore']
p=out/'results.part'
p.write_text(json.dumps(dict(refs=refs,rows=rows),indent=2)+'\n')
p.replace(out/'results.json')
