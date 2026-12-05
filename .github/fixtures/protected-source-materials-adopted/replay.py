"""Compare the Fourier gate's actual source prerequisite on a checkout without aggregate tools."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, tempfile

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

env=os.environ|dict(SCRIBE_DOTNET=shutil.which('dotnet'),MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),
                    MISE_ACTIVATE_AGGRESSIVE='1',DOTNET_EnableDiagnostics='0',MSBUILDDISABLENODEREUSE='1',
                    DOTNET_CLI_USE_MSBUILD_SERVER='0',STRATALINT_CACHE_WRITES='false')
for name in ('JUDGE_HIT','TRURETURING_SOURCE_ADMISSION','TRURETURING_ADMISSION','TRURETURING_SCRIBE_PROJECTION','CI_BASE'):
    env.pop(name,None)
assert git('diff','--name-only',refs['head'],refs['rollback'])=='Meta/current-admission/mise.toml'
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
        source=call(mode+'-source',['mise','-C','Meta/current-admission','exec','http:trureturing-admission','--','/usr/bin/env','-C',str(host),'trureturing-admission','check-source','--current','--protected-base',base])
        result=call(mode+'-gate',['make','gate','BASE='+base,'PURPOSE=pull-request'])
        checks=lines(result.stdout,b'CI_CHECK ')
        stage=one(checks,'source')
        reports=[json.loads(x) for x in source.stdout.splitlines() if x.startswith(b'{"executed":')]
        embedded=[json.loads(x) for x in result.stdout.splitlines() if x.startswith(b'{"executed":') and set(json.loads(x)['executed'])=={'SL-003','SL-015'}]
        def findings(v):
            return sorted((item['RuleId']['Value'],item['AdmissionEffect'],item['Path'],item['Message']) for item in v['diagnostics'])
        if mode=='candidate':
            assert source.returncode==stage['raw_exit']==0 and stage['status']=='success'
            assert len(reports)==len(embedded)==1 and set(reports[0]['executed'])=={'SL-003','SL-015'}
            diagnostics=findings(reports[0])
            assert findings(embedded[0])==diagnostics and all(row[1]==0 for row in diagnostics)
        else:
            assert source.returncode==stage['raw_exit']==2 and not reports and not embedded
            assert b'registered rule build input is absent: Meta/tools-release.json' in source.stderr
            diagnostics=[]
        rows.append(dict(case=mode,source=source.returncode,gate=result.returncode,gate_source=stage['raw_exit'],rules=sorted(reports[0]['executed']) if reports else [],count=len(diagnostics),diagnostics_sha256=hashlib.sha256(json.dumps(diagnostics,ensure_ascii=True,separators=(',',':')).encode()).hexdigest(),stages=[(c['check'],c['status'],c['raw_exit']) for c in checks]))
        assert not any((host/q).exists() for q in ('tools','Meta/tools-release.json','build/tools-releases'))
finally:
    git('switch','--quiet','--detach',previous)
assert rows[0]['source']==rows[-1]['source']==2
p=out/'results.part'
p.write_text(json.dumps(dict(refs=refs,rows=rows),indent=2)+'\n')
p.replace(out/'results.json')
