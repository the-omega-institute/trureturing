"""Replay the public report entry with the same Blueprint content in three revisions."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
base=os.environ['TEST_HOST_BASE']
head=os.environ['TEST_HOST_CANDIDATE']
fallback=os.environ['TEST_HOST_ROLLBACK']
stage=os.environ['TOOLS_PR']
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
documents=['Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs']
if stage=='155':
    documents.extend(['Blueprint/D5/S3/Analytic/PowerSeries/DottieInverseSeries.scribe.cs',
                      'Blueprint/D5/S3/Analytic/PowerSeries/ScalarComposition.scribe.cs'])
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def run(*cmd,**kw):return subprocess.run(cmd,check=True,**kw)
def sha(raw):return hashlib.sha256(raw).hexdigest()
def select():
    assert git('rev-parse','HEAD')==head and git('rev-parse','HEAD^')==base
    run('make','install-tools')
    run('make','-C','tools','dotnet','DOTNET_PROJECT=tools/StrataLint.Cli/StrataLint.Cli.csproj')
    paths=out/'paths';paths.write_bytes(b''.join(p.encode()+b'\0' for p in documents))
    plan=out/'scope.json'
    if Path('Meta/hosted-lean-cache-scope/mise.toml').is_file():
        env=os.environ | {'MISE_ACTIVATE_AGGRESSIVE':'1'}
        with plan.open('wb') as f:
            run('mise','-C','Meta/ci-unit-definition','exec','http:trureturing-scribe-lean-inputs','--','/usr/bin/env','-C',root,
                'trureturing-scribe','lean-inputs','--affected','--paths-from',paths,'--base',base,stdout=f,env=env)
        with (out/'cache-targets.txt').open('wb') as f:
            run('mise','-C','Meta/hosted-lean-cache-scope','exec','http:trureturing-compiled-judge-runtime','--','/usr/bin/env','-C',root,
                'trureturing-compiled-judge-runtime','cache-scope',root,plan,stdout=f,env=env)
    else:
        run(sys.executable,'tools/scripts/workflow/ci_pr_lean.py',paths,'--base',base,'--write-plan',plan)
        with (out/'cache-targets.txt').open('wb') as f:
            run(sys.executable,'tools/scripts/workflow/ci_pr_lean.py',paths,'--cache-targets','--read-plan',plan,stdout=f)
    scope=json.loads(plan.read_bytes())
    assert set(documents)<=set(scope['paths']) and scope['targets']
    assert (out/'cache-targets.txt').stat().st_size>0
def exercise():
    # Log only the target verifier/planner delegation, preserving every executed argument.
    actual=shutil.which('mise');assert actual
    bin_dir=out/'traced-bin';bin_dir.mkdir(exist_ok=True)
    shim=bin_dir/'mise'
    shim.write_text('#!'+sys.executable+'\nimport os,sys,json\nargs=sys.argv[1:]\nif "--report-batches" in args or ("trureturing-lean-report" in args and "verify" in args):\n    with open(os.environ["PAIR_CALLS"],"a") as f:f.write(json.dumps(args)+"\\n")\nos.execv('+repr(actual)+',['+repr(actual)+',*args])\n')
    shim.chmod(0o755)
    inputs={p:(root/p).read_bytes() for p in documents}
    rows=[]
    for mode,rev in [('original',base),('candidate',head),('rollback',fallback)]:
        run('git','switch','--quiet','--detach',rev)
        assert not git('status','--porcelain')
        assert all((root/p).read_bytes()==data for p,data in inputs.items())
        run('make','install-tools')
        calls=out/(mode+'-calls.jsonl')
        env=dict(os.environ,PATH=str(bin_dir)+':'+os.environ['PATH'],PAIR_CALLS=str(calls))
        try:
            for p,data in inputs.items():(root/p).write_bytes(data+b'\n')
            changed=git('diff','--name-only').splitlines();assert set(changed)==set(inputs)
            with (out/(mode+'.stdout')).open('wb') as stdout,(out/(mode+'.stderr')).open('wb') as stderr:
                process=subprocess.run(['make','test','BASE=HEAD'],env=env,stdout=stdout,stderr=stderr)
            if process.returncode:
                print((out/(mode+'.stderr')).read_text(errors='replace')[-3200:],flush=True)
            assert process.returncode==0
            lines=(out/(mode+'.stdout')).read_bytes().splitlines();plans=[];phases=[];results=[]
            for line in lines:
                if line.startswith(b'CI_PR_LEAN '):plans.append(line.decode())
                if line.startswith(b'LEAN_INSPECTOR_STAGE '):
                    item=json.loads(line.split(b' ',1)[1]);phases.append([item['phase'],item['status']])
                if line.startswith(b'{'):
                    item=json.loads(line)
                    if 'executed' in item:results.append(sha(json.dumps(item,sort_keys=True,separators=(',',':')).encode()))
            assert len(plans)==1 and 'report_targets=0 ' not in plans[0] and results
            assert phases==[['prepare','passed'],['report','passed']]
            if stage=='133':
                # Use the host's Markdown emission as well. Restore original bytes after the comparison.
                md=[Path(p.removesuffix('.scribe.cs')+'.md') for p in documents]
                old={p:p.read_bytes() for p in md}
                try:
                    for p in md:p.unlink()
                    with (out/(mode+'-emit.stdout')).open('wb') as of,(out/(mode+'-emit.stderr')).open('wb') as ef:
                        run('make','emit','BASE=HEAD','PATHS='+str(out/'paths'),env=env,stdout=of,stderr=ef)
                    rendered={str(p):sha(p.read_bytes()) for p in md}
                    assert all(p.read_bytes()==raw for p,raw in old.items())
                finally:
                    for p,raw in old.items():p.write_bytes(raw)
            else:rendered={}
            invocations=[json.loads(x) for x in calls.read_text().splitlines()] if calls.exists() else []
            if stage=='155':
                assert any('--report-batches' in args for args in invocations)==(mode=='candidate'),invocations
            else:
                assert any('verify' in args for args in invocations)==(mode=='candidate'),invocations
            rows.append(dict(mode=mode,revision=rev,plans=plans,phases=phases,admission=results,
                             inputs={p:sha((root/p).read_bytes()) for p in inputs},markdown=rendered,delegations=invocations))
            print(mode,plans,phases,results,rendered,len(invocations),flush=True)
        finally:
            for p,data in inputs.items():(root/p).write_bytes(data)
    def result(row):return {k:v for k,v in row.items() if k not in ['mode','revision','delegations']}
    assert result(rows[0])==result(rows[1])==result(rows[2])
    (out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
if sys.argv[1]=='select':select()
elif sys.argv[1]=='exercise':exercise()
else:raise SystemExit(2)
