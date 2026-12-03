"""Exercise a backfill source checkout alongside the workflow's separate sparse controller."""
from pathlib import Path
import hashlib,json,os,subprocess,yaml
w=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'backfill-toolchain'
out.mkdir(parents=True,exist_ok=True)
base=os.environ['BACKFILL_BASE'];head=os.environ['BACKFILL_HEAD'];historic=os.environ['BACKFILL_HISTORICAL']
wf='.github/workflows/ci-lean-report-backfill.yml'
pin='Meta/analysis-toolchain/mise.toml'
def git(cwd,*args,**kw):
    return subprocess.check_output(['git','-C',cwd,*args],text=True,**kw).strip()
def job(rev):
    return yaml.safe_load(git(w,'show',rev+':'+wf))['jobs']['backfill']
old,new=job(base),job(head)
assert git(w,'rev-parse',head+'^')==base and git(w,'diff','--name-only',base,head)==wf
def route(job):
    return next(i for i,s in enumerate(job['steps']) if 'lean-toolchain --github-path "$GITHUB_PATH"' in s.get('run',''))
i,j=route(old),route(new)
assert j==i+1 and old['steps'][i+1:]==new['steps'][j+1:]
assert old['steps'][:1]==new['steps'][:1] and old['steps'][2:i]==new['steps'][2:j-1]
assert {k:v for k,v in old.items() if k!='steps'}=={k:v for k,v in new.items() if k!='steps'}
sparse=old['steps'][1]['with']['sparse-checkout'].splitlines()
current_sparse=new['steps'][1]['with']['sparse-checkout'].splitlines()
assert [x for x in current_sparse if x!='/'+pin]==sparse and current_sparse.count('/'+pin)==1
reg=old['steps'][i+1]
assert reg['run']=='lake -d Reg env true' and '.config/mise/conf.d/reg-interface.toml' in reg['if']
assert old['steps'][1]['with']['path']=='build/report-workflow'
setup=new['steps'][j-1]['with']
assert setup['working_directory']=='build/report-workflow/Meta/analysis-toolchain'
assert new['steps'][j]['run'].split()[2]=='build/report-workflow/Meta/analysis-toolchain'
assert old['steps'][-1]['with']['operation']=='backfill'
env=dict(os.environ)
def execute(label,script,cwd,extra,check=True):
    child=subprocess.run(['bash','-e','-o','pipefail','-c',script],cwd=cwd,env={**env,**extra},capture_output=True)
    for side in ('stdout','stderr'):(out/(label+'.'+side)).write_bytes(getattr(child,side))
    if check and child.returncode:raise RuntimeError((label,child.returncode,child.stderr[-1400:]))
    return child
def wt(path,rev):
    if not path.exists():git(w,'worktree','add','--quiet','--detach',str(path),rev)
    assert git(path,'rev-parse','HEAD')==rev
if subprocess.run(['git','cat-file','-e',historic+'^{commit}'],cwd=w,stderr=subprocess.DEVNULL).returncode:
    git(w,'fetch','--no-write-fetch-head','--no-tags','--refmap=','origin',historic)
cases=[]; contexts=[]
for source,rev in [('current',base),('historical',historic)]:
    root=out.parent/('backfill-source-'+source)
    wt(root,rev)
    control=root/'build/report-workflow'
    control.parent.mkdir(exist_ok=True)
    if not control.exists():git(w,'worktree','add','--quiet','--detach','--no-checkout',str(control),base)
    regdir=control/'.config/mise/conf.d'
    e=dict(GITHUB_WORKSPACE=str(root),TRURETURING_REG_CONFIG_DIR=str(regdir),MISE_TRUSTED_CONFIG_PATHS=str(root))
    for mode,candidate,yml,route_index in [('original',base,old,i),('candidate',head,new,j),('rollback',base,old,i)]:
        pre=source+'-'+mode
        git(control,'sparse-checkout','set','--no-cone','--stdin',input=yml['steps'][1]['with']['sparse-checkout']+'\n')
        git(control,'checkout','--quiet','--detach',candidate)
        assert (control/pin).is_file()==(mode=='candidate')
        cfg=regdir/'reg-interface.toml'
        assert cfg.is_file()
        scoped={**e,'MISE_OVERRIDE_CONFIG_FILENAMES':cfg.name,'MISE_CEILING_PATHS':str(regdir.parent)}
        execute(pre+'-reg-tools','mise -C "$TRURETURING_REG_CONFIG_DIR" install',root,scoped)
        scripts=next(x for x in yml['steps'] if 'install-report-tools.sh' in x.get('run',''))['run']
        actions_env=out/(pre+'.env')
        execute(pre+'-source-tools',scripts,root,{**e,'GITHUB_ENV':str(actions_env),'REPORT_BACKFILL_MINUTES':'180'})
        release=json.loads((root/'Meta/tools-release.json').read_bytes())
        assert (root/'tools/.release-sha256').read_text().strip()==release['sha256']
        if mode=='candidate':
            execute(pre+'-installation','mise -C '+setup['working_directory']+' install '+setup['install_args'],root,e)
        command=yml['steps'][route_index]
        common={**e,**command.get('env',{})}
        config=root/'lean-toolchain'; before=config.read_bytes()
        legacy=root/'tools/scripts/workflow/install-lean-toolchain.sh'
        saved=out/(pre+'-legacy.sh')
        for case in ['valid','empty','missing','without-script']:
            tag=pre+'-'+case
            github_path=out/(tag+'.path')
            github_path.unlink(missing_ok=True)
            try:
                if case=='empty':config.write_bytes(b'')
                if case=='missing':config.unlink()
                if case=='without-script':legacy.rename(saved)
                child=execute(tag,command['run'],root,{**common,'GITHUB_PATH':str(github_path)},False)
                paths=github_path.read_text().splitlines() if github_path.exists() else []
                lake=[l for l in child.stdout.decode().splitlines() if l.startswith('Lake version')]
                expected=0 if case=='valid' or (case=='without-script' and mode=='candidate') else (127 if case=='without-script' else 1)
                assert child.returncode==expected and len(lake)==len(paths)==int(expected==0),(tag,child.returncode,child.stderr[-1200:])
                row=dict(source=source,mode=mode,case=case,exit=expected,lake=lake,path=paths)
                if case=='valid' and (root/'.config/mise/conf.d/reg-interface.toml').is_file():
                    execute(tag+'-reg',reg['run'],root,{**e,'PATH':paths[0]+os.pathsep+env['PATH']})
                    row['reg_exit']=0
                cases.append(row)
            finally:
                if case in ('empty','missing'):config.write_bytes(before)
                if case=='without-script' and saved.is_file():saved.rename(legacy)
        contexts.append(dict(source=source,mode=mode,sha=rev,controller=candidate,tools=release,toolchain=hashlib.sha256(before).hexdigest(),has_reg=(root/'.config/mise/conf.d/reg-interface.toml').is_file()))
        print(pre,release['version'],flush=True)
        (out/'partial.json').write_text(json.dumps(cases)+'\n')
for source in ('current','historical'):
    for case in ('valid','empty','missing'):
        selected=[{k:v for k,v in r.items() if k!='mode'} for r in cases if r['source']==source and r['case']==case]
        assert len(selected)==3 and selected[0]==selected[1]==selected[2]
assert len(cases)==24 and sum(r.get('reg_exit')==0 for r in cases)==3
(out/'results.json').write_text(json.dumps(dict(base=base,head=head,contexts=contexts,cases=cases),indent=2)+'\n')
