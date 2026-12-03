"""Compare the generation worker's actual parent builder and consumer on two source releases."""
from pathlib import Path
import hashlib, json, os, shutil, subprocess, yaml
repo=Path.cwd()
temp=Path(os.environ['RUNNER_TEMP'])
out=temp/'compiler-probe'
out.mkdir(parents=True,exist_ok=True)
base,head,hist=(os.environ[k] for k in ('PROBE_BASE','PROBE_HEAD','PROBE_HISTORY'))
wf='.github/workflows/ci-lean-generation-compile.yml'
pin='Meta/compiler-producer/mise.toml'
def git(w,*args,**kw):
    return subprocess.check_output(['git','-C',w,*args],text=True,**kw).strip()
def job(sha):
    return yaml.safe_load(git(repo,'show',sha+':'+wf))['jobs']['build']
def step(steps,key,value):
    match,=[s for s in steps if s.get(key)==value]
    return match
def checkout(dst,sha,patterns=None):
    if not dst.exists():git(repo,'worktree','add','--quiet','--detach','--no-checkout',str(dst),sha)
    if patterns is not None:git(dst,'sparse-checkout','set','--no-cone','--stdin',input=patterns+'\n')
    git(dst,'checkout','--quiet','--detach',sha)
    assert git(dst,'rev-parse','HEAD')==sha
def execute(script,w,env,label):
    r=subprocess.run(['bash','-e','-o','pipefail','-c',script],cwd=w,env=env,capture_output=True)
    (out/(label+'.stdout')).write_bytes(r.stdout)
    (out/(label+'.stderr')).write_bytes(r.stderr)
    assert r.returncode==0,(label,r.stderr[-1200:],r.stdout[-700:])
    return r
oldjob,newjob=job(base),job(head)
assert {k:v for k,v in oldjob.items() if k!='steps'}=={k:v for k,v in newjob.items() if k!='steps'}
old,new=oldjob['steps'],newjob['steps']
original,candidate=step(old,'id','producer'),step(new,'id','producer')
assert original['if']==candidate['if']=="inputs.kind != 'report' && steps.assignment.outputs.assemble_only != 'true'"
co_name='Check out the Reg installation configuration from the workflow revision'
oldco,newco=step(old,'name',co_name),step(new,'name',co_name)
assert newco['with']['ref']==oldco['with']['ref']=='${{ github.workflow_sha }}'
assert set(newco['with']['sparse-checkout'].splitlines())==set(oldco['with']['sparse-checkout'].splitlines())|{'/'+pin}
assert [s for s in old if s not in (original,oldco)]==[s for s in new if s not in (candidate,newco)]
assert set(git(repo,'diff','--name-only',base,head).splitlines())=={pin,wf,'Meta/FILEMAP.toml'}
build_action='.github/actions/lean-publication-plan/action.yml'
parent=step(yaml.safe_load(git(repo,'show',base+':'+build_action))['runs']['steps'],'name','Build the shared compiler cache reader')['run']
setup=step(old,'name',"Install the source's pinned tools")['run']
if subprocess.run(['git','cat-file','-e',hist+'^{commit}'],cwd=repo,stderr=subprocess.DEVNULL).returncode:
    git(repo,'fetch','--no-write-fetch-head','--no-tags','--refmap=','origin',hist)
cases=[];sources=[]
for label,sha in [('current',base),('historical',hist)]:
    w=temp/('compiler-source-'+label)
    checkout(w,sha)
    local=temp/('compiler-parent-'+label);local.mkdir(exist_ok=True)
    cfg=w/'reg-interface-workflow'
    checkout(cfg,head,newco['with']['sparse-checkout'])
    env=dict(os.environ,GITHUB_WORKSPACE=str(w),RUNNER_TEMP=str(local),MISE_TRUSTED_CONFIG_PATHS=str(w),
             COMPILER_SOURCE=sha,WORKFLOW_SHA=base,COMPILER_PARENT_RUN=os.environ['GITHUB_RUN_ID'],COMPILER_PARENT_ATTEMPT=os.environ['GITHUB_RUN_ATTEMPT'])
    execute(setup,w,env,label+'-source-tools')
    prepared=local/'compiler-producer'
    assert not prepared.exists()
    execute(parent,w,env,label+'-build')
    assert prepared.is_dir()
    lock=json.loads((w/'Meta/tools-release.json').read_bytes())
    sources.append(dict(label=label,source=sha,release=lock['version'],pin=lock['sha256'],dll=hashlib.sha256((prepared/'StrataLint.Lean.dll').read_bytes()).hexdigest()))
    bundle=local/'compiler-parent'/('compiler-resume-plan-'+env['COMPILER_PARENT_ATTEMPT'])/'compiler-producer'
    bundle.parent.mkdir(parents=True,exist_ok=True)
    legacy=w/'tools/scripts/workflow/judge-lean-producer.sh'
    moved=local/'saved-probe.sh'
    for case in ('selected','absent','miss-deps','miss-runtime','non-runnable','wrong-source','wrong-pin','wrong-run','wrong-attempt','wrong-digest','no-legacy-script'):
        if bundle.exists():shutil.rmtree(bundle)
        if case!='absent':
            shutil.copytree(prepared,bundle)
            (bundle/'parent-attempt').write_text(env['COMPILER_PARENT_ATTEMPT']+'\n')
            wrong={'wrong-source':'source','wrong-pin':'tools-pin','wrong-run':'parent-run','wrong-attempt':'parent-attempt'}
            if case in wrong:(bundle/wrong[case]).write_text('different\n')
            if case=='miss-deps':(bundle/'StrataLint.Lean.deps.json').unlink()
            if case=='miss-runtime':(bundle/'StrataLint.Lean.runtimeconfig.json').unlink()
            if case=='non-runnable':(bundle/'StrataLint.Lean.dll').write_bytes(b'incomplete assembly\n')
            manifest=bundle/'SHA256SUMS'
            manifest.write_text(''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  ./'+p.relative_to(bundle).as_posix()+'\n' for p in sorted(bundle.rglob('*')) if p.is_file() and p!=manifest))
            if case=='wrong-digest':(bundle/'parent-run').write_text(env['COMPILER_PARENT_RUN'])
        if case=='no-legacy-script':legacy.rename(moved)
        try:
            for mode,route in [('original',original),('candidate',candidate),('rollback',original)]:
                tag=label+'-'+case+'-'+mode
                exports=out/(tag+'.env');outputs=out/(tag+'.outputs')
                exports.write_bytes(b'');outputs.write_bytes(b'')
                r=execute(route['run'],w,env|{'GITHUB_ENV':str(exports),'GITHUB_OUTPUT':str(outputs)},tag)
                ready=case=='selected' or (case=='no-legacy-script' and mode=='candidate')
                assert outputs.read_text().splitlines()==(['ready=true'] if ready else [])
                assert exports.read_text().splitlines()==(['STRATALINT_LEAN_PRODUCER_DLL='+str(bundle.resolve()/'StrataLint.Lean.dll')] if ready else [])
                selected=[s for s in r.stderr.decode().splitlines() if s.startswith('JUDGE_LEAN_PRODUCER ')]
                if ready:assert selected==['JUDGE_LEAN_PRODUCER reused']
                cases.append(dict(source=label,mode=mode,case=case,exit=r.returncode,ready=ready,probe=selected))
        finally:
            if moved.exists():moved.rename(legacy)
    print(label,len(cases),flush=True)
assert len(cases)==66
for item in cases:
    if item['mode']=='candidate' and item['case']!='no-legacy-script':
        same=[v for v in cases if v['case']==item['case'] and v['source']==item['source']]
        assert len(same)==3 and len({json.dumps({k:v for k,v in row.items() if k!='mode'},sort_keys=True) for row in same})==1
(out/'results.json').write_text(json.dumps(dict(base=base,head=head,sources=sources,cases=cases),indent=2)+'\n')
