from pathlib import Path
import hashlib,json,os,platform,re,shutil,subprocess,sys,tomllib,yaml
repo=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'release-seed-restore-output';out.mkdir(parents=True,exist_ok=True)
base=os.environ['SEED_BASE'];head=os.environ['SEED_HEAD'];hist='5ca58ad50c2c8d2c7dcc1b961358c5a3df940067'
action='.github/actions/lean-cache-release-seed/action.yml';wf='.github/workflows/ci-publication-verify.yml'
def git(*args,cwd=repo):return subprocess.check_output(['git',*args],cwd=cwd,text=True).strip()
def step(rev):
    doc=yaml.safe_load(git('show',rev+':'+action))
    if rev==hist:
        return next(s for s in doc['runs']['steps'] if 'args=(--dependency-key' in s.get('run',''))
    return next(s for s in doc['runs']['steps'] if s.get('name')=='Validate and install the dependency seed')
def receipt(p):
    if not p.exists():return None
    return json.loads(p.read_bytes())
def test(revision,history):
    work=out/('historical' if history else 'current')
    if not work.exists():git('worktree','add','--quiet','--detach',str(work),revision)
    assert git('rev-parse','HEAD',cwd=work)==revision
    env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(work),MISE_CEILING_PATHS=str(work.parent),GITHUB_WORKSPACE=str(work),HANDOFF='auto',AVAILABLE='1',RESUMED='0',COMPLETE='false',PROJECT_KEY='',PROJECT_OUTCOME='skipped',GITHUB_JOB='cache',GITHUB_RUN_ID='117',GITHUB_RUN_ATTEMPT='2',GITHUB_REF='refs/heads/integration-cache-seed-test',STRATALINT_CACHE_CHECKED_OUT_SHA=revision)
    if sys.platform=='darwin':env['PATH']='/opt/homebrew/bin:'+env['PATH']
    if not (work/'tools/scripts/worktree/lean_actions.py').exists():
        args=[sys.executable,'-I','-B','.github/scripts/install-tools.py']
        archive=os.environ.get('SEED_CACHED_ARCHIVES','')
        if archive:
            lock=json.loads((work/'Meta/tools-release.json').read_bytes());f=Path(archive)/(lock['sha256']+'.tar.gz')
            if f.is_file():args+=['--archive',str(f)]
        subprocess.run(args,cwd=work,env=env,check=True)
    modes={'original':step(hist if history else base),'candidate':step(hist if history else head),'rollback':step(hist if history else base)}
    if not history:
        assert 'Meta/publication-dependency-cache' in modes['candidate']['run']
        assert {k:v for k,v in modes['original'].items() if k!='run'}=={k:v for k,v in modes['candidate'].items() if k!='run'}
    else:assert all(v==modes['original'] for v in modes.values())
    mathlib,=[p['rev'] for p in json.loads((work/'lake-manifest.json').read_bytes())['packages'] if p['name']=='mathlib']
    system=platform.system().lower();arch={'x86_64':'x64','aarch64':'arm64'}.get(platform.machine(),platform.machine())
    key='lean-dependency-v4-'+mathlib+'-'+system+'-'+arch+'-12-1'
    packages=work/'.lake/packages';cache=work/'build/lean-cache'
    stamp=work/'.lake/.stratalint-lean-cache-stamp.json';record=cache/'dependency-restored.json'
    saved=out/('saved-'+work.name);saved.mkdir(exist_ok=True)
    names=[packages,cache,stamp]
    for item in names:
        if item.exists():
            previous=saved/item.name
            assert not previous.exists(),previous
            item.rename(previous)
    try:
        for case,outcome,matched,layout,status in [
            ('hit', 'success',key,'valid','restored'),('no-marker','success',key,'no-marker','restored'),
            ('bad-marker','success',key,'bad-marker','restored'),('no-packages','success',key,'missing','miss'),
            ('foreign-key','success','different-partition','valid','miss'),('no-key','success','','valid','miss'),
            ('miss','','','valid','miss'),('skipped','skipped','','valid','miss'),('failure','failure',key,'valid','miss'),
            ('cancelled','cancelled',key,'valid','miss'),('bad-outcome','unexpected',key,'valid',None)]:
            group=[]
            for mode,s in modes.items():
                if packages.exists():shutil.rmtree(packages)
                if cache.exists():shutil.rmtree(cache)
                stamp.unlink(missing_ok=True);cache.mkdir(parents=True);record.write_text('{"stale":true}')
                if layout!='missing':
                    packages.mkdir(parents=True);(packages/'present.txt').write_text('retained dependency\n')
                    if layout not in ('no-marker','missing'):
                        (packages/'.stratalint-actions-inputs.json').write_text(json.dumps({'inputs_sha256':'fa'*32} if layout=='valid' else {}))
                envfile=out/'github-env';envfile.write_bytes(b'')
                v=subprocess.run(['bash','-eo','pipefail','-c',s['run']],cwd=work,env=env|dict(DEPENDENCY_KEY=matched,DEPENDENCY_OUTCOME=outcome,GITHUB_ENV=str(envfile),PYTHONDONTWRITEBYTECODE='1'),capture_output=True)
                label='-'.join((work.name,case,mode))
                for stream in ('stdout','stderr'):(out/(label+'.'+stream)).write_bytes(getattr(v,stream))
                receipts=[json.loads(line.split(b' ',1)[1]) for line in v.stdout.splitlines() if line.startswith(b'LEAN_ACTIONS_CACHE ')]
                assert (v.returncode,len(receipts))==((0,1) if status else (2,0)),(label,v.returncode,receipts,v.stderr[-700:])
                if status is not None:assert receipts[0]['status']==status,(label,receipts)
                observation=dict(exit=v.returncode,receipts=receipts,stamp=receipt(stamp),record=receipt(record),files=sorted(p.relative_to(packages).as_posix() for p in packages.rglob('*')),env=envfile.read_text())
                rows.append(dict(layout=work.name,case=case,mode=mode,observation=observation));group.append(observation)
            assert group[0]==group[1]==group[2],(work.name,case,group)
            print(work.name,case,flush=True)
    finally:
        for item in names:
            if item.is_dir():shutil.rmtree(item)
            elif item.exists():item.unlink()
            previous=saved/item.name
            if previous.exists():previous.rename(item)
assert git('diff','--name-only',base,head).splitlines()==sorted([action,wf])
assert 'Meta/publication-dependency-cache/mise.toml' in git('show',head+':'+wf)
rows=[]
for rev in (head,hist):
    if subprocess.run(['git','cat-file','-e',rev+'^{commit}'],stderr=subprocess.DEVNULL).returncode:git('fetch','--no-write-fetch-head','--no-tags','--refmap=','origin',rev)
    test(rev,rev==hist)
(out/'results.json').write_text(json.dumps(dict(base=base,head=head,historical=hist,rows=rows),indent=2)+'\n')
print(len(rows),flush=True)
