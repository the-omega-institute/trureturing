from pathlib import Path
import json, os, shutil, subprocess, sys

case = Path(sys.argv[1]).resolve()
host = Path(sys.argv[2]).resolve()
out = Path(sys.argv[3]).resolve()
out.mkdir(parents=True, exist_ok=True)
candidate = json.loads((case/'host-candidate.json').read_text())
business = json.loads((case/'business.json').read_text())
binding = 'Meta/ReportProducers/scribe-published-inputs.json'
profiles = ['Meta/local-gate/mise.toml', 'Meta/ci-unit-definition/mise.toml']
business_path = business['path']
working_file = host / business_path
changed = out/'changed-paths'
env = dict(os.environ, CI_BASE='HEAD', RUNNER_TEMP=str(out), CI_CHANGED_PATHS_FILE=str(changed),
           MISE_ACTIVATE_AGGRESSIVE='1', MISE_TRUSTED_CONFIG_PATHS=str(host), MISE_CEILING_PATHS=str(host.parent))
if sys.platform == 'darwin':
    env['PATH'] = '/opt/homebrew/bin:'+env['PATH']
env['STRATALINT_CI_COMPUTE_BUDGET'] = str(out/'current-budget')
results = []
def run(args,**kwargs):
    return subprocess.run(args, cwd=host, env=env, **kwargs)
def git(*args):
    return run(['git',*args],check=True,stdout=subprocess.PIPE,text=True).stdout.strip()
def with_tools(profile, tools, command):
    return ['mise','-C',profile,'exec',*['http:'+x for x in tools],'--','/usr/bin/env','-C',str(host),*command]
def evaluate(label, args, want=0, error='', scope=None):
    r=run(args,capture_output=True)
    (out/(label+'.stdout')).write_bytes(r.stdout)
    (out/(label+'.stderr')).write_bytes(r.stderr)
    assert r.returncode==want and error.encode() in r.stderr,(label,r.returncode,r.stderr[-3500:],r.stdout[-500:])
    plan = None if want or scope is False else json.loads(scope.read_bytes() if scope else r.stdout)
    row=dict(label=label,exit=r.returncode,plan=plan)
    if error:row['error']=error
    results.append(row)
    (out/'verified.json').write_text(json.dumps(results,indent=2)+'\n')
    print(label,r.returncode,'targets',len(plan['targets']) if plan else None,flush=True)
    return plan
def manifest(*paths):changed.write_bytes(b''.join(p.encode()+b'\0' for p in paths))
def scribe(label,*args,**kwargs):
    cmd=['trureturing-scribe','lean-inputs','--affected','--paths-from',str(changed),'--base','HEAD']
    return evaluate(label,with_tools('Meta/local-gate',['trureturing-scribe-lean-inputs'],cmd),*args,**kwargs)
def current(label):
    scope=out/(label+'.json')
    if scope.exists():scope.unlink()
    budget=out/'current-budget'
    if budget.exists():budget.unlink()
    run(with_tools('Meta/ci-unit-definition',['chrono-ci'],['chrono-ci','budget-seconds','restore',str(budget),'7200','7200']),check=True)
    cmd=['trureturing-ci-check','current','lean-plan','--scope-file',str(scope)]
    return evaluate(label,with_tools('Meta/ci-unit-definition',['chrono-ci','trureturing-ci-check','trureturing-scribe-lean-inputs'],cmd),scope=scope)

def test_business(label):
    working_file.write_bytes((case/'a.result.json').read_bytes())
    assert git('hash-object',business_path)==business['before']
    git('add','--',business_path)
    git('commit','--allow-empty','-m','Replay the real Evidence predecessor in an isolated test')
    before=working_file.read_bytes()
    try:
        working_file.write_bytes((case/'b.result.json').read_bytes())
        assert git('hash-object',business_path)==business['after']
        assert git('diff','--name-only')==business_path
        manifest(business_path)
        direct=scribe(label+'-local-gate-planner')
        ci=current(label+'-ci-current')
        assert direct=={k:v for k,v in ci.items() if k!='cache_suites'} and ci['cache_suites']==[]
        return direct
    finally:
        working_file.write_bytes(before)

def release_migration():
    initial=git('rev-parse','HEAD')
    assert initial==candidate['head'] and not git('status','--porcelain')
    try:
        git('checkout','--detach',candidate['base'])
        original=test_business('historical')
        git('checkout','--detach',candidate['head'])
        adopted=test_business('candidate')
        assert original==adopted
        evaluate('make-filemap',['make','filemap'],scope=False)
        assert binding in (host/'Generated/FILEMAP.md').read_text()
        fmap=out/'filemap-scope.json'
        fmap.write_text(json.dumps(dict(paths=sorted(candidate['files']),actors=False)))
        evaluate('make-filemap-conform',['make','filemap-conform','FILEMAP_SCOPE='+str(fmap)],scope=False)
        assert 'FILEMAP_SCOPE ' in (out/'make-filemap-conform.stdout').read_text()
        manifest(binding)
        base_spec=(host/binding).read_bytes()
        try:
            for i,p in enumerate([binding,*profiles]):
                file=host/p; original_bytes=file.read_bytes()
                try:
                    file.write_bytes(original_bytes+b'\n')
                    manifest(p)
                    plan=scribe('projection-'+str(i))
                    assert 'D5.S0.Conventions.TotalCode' in plan['targets'],plan
                finally:file.write_bytes(original_bytes)
            manifest(business_path)
            invalid=json.loads(base_spec)
            invalid['compiled_project_sources_sha256']='0'*64
            (host/binding).write_text(json.dumps(invalid))
            scribe('reject-compiled-set-checksum',2,'compiled Scribe project source checksum does not match')
            lock_invalid=json.loads(base_spec)
            assert lock_invalid['sources'][2]['path']=='tools/StrataLint.Scribe/packages.lock.json'
            lock_invalid['sources'][2]['sha256']='0'*64
            (host/binding).write_text(json.dumps(lock_invalid))
            scribe('reject-published-nuget-lock',2,'published Scribe source checksum does not match')
            (host/binding).write_bytes(base_spec)
            aggregate=host/'Meta/tools-release.json'
            cache=host/'build/tools-releases'
            tmp=out/'lockless'
            tmp.mkdir(exist_ok=True)
            moved=[]
            try:
                for f in (aggregate,host/'tools',cache):
                    f.rename(tmp/f.name);moved.append(f)
                scribe('without-lock-reaches-next-registration',2,'references absent input: tools/StrataLint.Lean/StrataLint.Lean.csproj')
                (host/binding).write_text(json.dumps(invalid))
                scribe('without-lock-reject-compiled-set',2,'compiled Scribe project source checksum does not match')
            finally:
                for f in reversed(moved):(tmp/f.name).rename(f)
        finally:(host/binding).write_bytes(base_spec)
        # Roll back only this component's installation and declarations on its adopted snapshot.
        git('restore','--source='+candidate['base'],'--staged','--worktree','--',*candidate['files'])
        git('commit','-m','Roll back only the Scribe producer and its two registered callers')
        assert git('diff','--name-only',candidate['base'],'HEAD') in ('',business_path)
        rollback=test_business('rollback')
        assert rollback==original
    finally:
        assert not git('status','--porcelain'),git('status','--porcelain')
        git('checkout','--detach',initial)
release_migration()
