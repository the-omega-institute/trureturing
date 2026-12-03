"""Replay the generation compiler's toolchain at its full and assembly-only source checkouts."""
from pathlib import Path
import json,os,subprocess,yaml
repo=Path.cwd()
temp=Path(os.environ['RUNNER_TEMP'])
out=temp/'generation-toolchain'
out.mkdir(parents=True,exist_ok=True)
base=os.environ['GEN_BASE'];head=os.environ['GEN_HEAD'];hist=os.environ['GEN_HISTORICAL']
workflow='.github/workflows/ci-lean-generation-compile.yml'
pin='Meta/analysis-toolchain/mise.toml'
def git(root,*args,**kw):
    return subprocess.check_output(['git','-C',root,*args],text=True,**kw).strip()
def job(rev):
    return yaml.safe_load(git(repo,'show',rev+':'+workflow))['jobs']['build']
def only(rows,predicate):
    item,=[r for r in rows if predicate(r)]
    return item
def checkout(root,sha,patterns=None,cone=False):
    root.parent.mkdir(parents=True,exist_ok=True)
    if not root.exists():git(repo,'worktree','add','--quiet','--detach','--no-checkout',str(root),sha)
    if patterns is not None:
        git(root,'sparse-checkout','set','--cone' if cone else '--no-cone','--stdin',input=patterns+'\n')
    git(root,'checkout','--detach','--quiet',sha)
    assert git(root,'rev-parse','HEAD')==sha
def execute(label,root,env,script,check=True):
    result=subprocess.run(['bash','-e','-o','pipefail','-c',script],cwd=root,env=env,capture_output=True)
    for side in ('stdout','stderr'):(out/(label+'.'+side)).write_bytes(getattr(result,side))
    if check and result.returncode:raise RuntimeError((label,result.returncode,result.stderr[-1000:]))
    return result
if subprocess.run(['git','cat-file','-e',hist+'^{commit}'],cwd=repo,stderr=subprocess.DEVNULL).returncode:
    git(repo,'fetch','--no-write-fetch-head','--no-tags','--refmap=','origin',hist)
assert git(repo,'diff','--name-only',base,head)==workflow
lhs,rhs=job(base),job(head)
assert {k:v for k,v in lhs.items() if k!='steps'}=={k:v for k,v in rhs.items() if k!='steps'}
orig,cand=lhs['steps'],rhs['steps']
def toolrow(step):
    return 'lean-toolchain --github-path' in step.get('run','')
i,j=orig.index(only(orig,toolrow)),cand.index(only(cand,toolrow))
assert j==i+1 and orig[i+1:]==cand[j+1:]
regco=lambda s:s.get('with',{}).get('path')=='reg-interface-workflow'
oldco,newco=only(orig,regco),only(cand,regco)
assert 'if' not in oldco and newco['with']['ref']=='${{ github.workflow_sha }}'
assert set(newco['with']['sparse-checkout'].splitlines())==set(oldco['with']['sparse-checkout'].splitlines())|{'/'+pin}
sparse=only(orig,lambda s:s.get('name')=='Check out shard assembly inputs')
assert sparse['if']=="steps.assignment.outputs.assemble_only == 'true'" and sparse['with']['ref']=='${{ inputs.source }}'
assert orig[i+1]['if'].startswith("steps.assignment.outputs.assemble_only != 'true'") and "lake -d Reg env true" in orig[i+2]['run']
keys=only(orig,lambda s:s.get('id')=='keys')['run']
setup=only(orig,lambda s:s.get('name')=="Install the source's pinned tools")['run']
before=[s for s in orig[:i] if not regco(s)]
after=[s for s in cand[:j-1] if not regco(s)]
assert before==after
assert git(repo,'rev-parse',base+':.github/scripts/install-report-tools.sh')==git(repo,'rev-parse',head+':.github/scripts/install-report-tools.sh')
cases=[]; contexts=[]
for source,sha in [('current',base),('historical',hist)]:
    for shape in ('full','assembly'):
        root=temp/('generation-'+source+'-'+shape)
        checkout(root,sha,sparse['with']['sparse-checkout'] if shape=='assembly' else None,True)
        assert (root/'lean-toolchain').is_file() and (root/'D5').is_dir()==(shape=='full')
        cfg=root/'reg-interface-workflow/.config/mise/conf.d'
        for mode,rev,steps,route,reg_config in [('original',base,orig,i,oldco),('candidate',head,cand,j,newco),('rollback',base,orig,i,oldco)]:
            tag=source+'-'+shape+'-'+mode
            control=root/reg_config['with']['path']
            checkout(control,rev,reg_config['with']['sparse-checkout'])
            assert (control/pin).is_file()==(mode=='candidate')
            env=dict(os.environ,PATH=os.environ['PATH'],MISE_TRUSTED_CONFIG_PATHS=str(root),GITHUB_WORKSPACE=str(root),TRURETURING_REG_CONFIG_DIR=str(cfg),COMPILER_SOURCE=sha,WORKFLOW_SHA=base,FULL_BUILD='0')
            execute(tag+'-reg-tools',root,dict(env,MISE_OVERRIDE_CONFIG_FILENAMES='reg-interface.toml',MISE_CEILING_PATHS=str(cfg.parent)),'mise -C "$TRURETURING_REG_CONFIG_DIR" install')
            execute(tag+'-tools',root,env,setup)
            source_pin=json.loads((root/'Meta/tools-release.json').read_bytes())
            assert (root/'tools/.release-sha256').read_text().strip()==source_pin['sha256']
            key_file=out/(tag+'.keys')
            key_file.unlink(missing_ok=True)
            has_profile=(root/'Meta/publication-dependency-cache/mise.toml').is_file()
            execute(tag+'-keys',root,dict(env,GITHUB_OUTPUT=str(key_file),HISTORICAL_SOURCE=str(sha!=base and not has_profile).lower(),MISE_ACTIVATE_AGGRESSIVE='1'),keys)
            key,=[s.split('=',1)[1] for s in key_file.read_text().splitlines() if s.startswith('elan_key=')]
            if mode=='candidate':
                install=steps[route-1]['with']
                assert install['working_directory']=='reg-interface-workflow/Meta/analysis-toolchain'
                execute(tag+'-installation',root,env,'mise -C '+install['working_directory']+' install '+install['install_args'])
            toolchain=root/'lean-toolchain'
            raw=toolchain.read_bytes()
            script=root/'tools/scripts/workflow/install-lean-toolchain.sh'
            moved=out/(tag+'-legacy')
            for case in ('valid','empty','absent','without-script'):
                label=tag+'-'+case
                path=out/(label+'.path')
                path.unlink(missing_ok=True)
                try:
                    if case=='empty':toolchain.write_bytes(b'')
                    if case=='absent':toolchain.unlink()
                    if case=='without-script':script.rename(moved)
                    invocation=steps[route]
                    result=execute(label,root,{**env,**invocation.get('env',{}),'GITHUB_PATH':str(path)},invocation['run'],False)
                    paths=path.read_text().splitlines() if path.exists() else []
                    lake=[line for line in result.stdout.decode().splitlines() if line.startswith('Lake version')]
                    expected=0 if case=='valid' or (case=='without-script' and mode=='candidate') else 127 if case=='without-script' else 1
                    assert result.returncode==expected and len(lake)==len(paths)==int(expected==0),(label,result.returncode,result.stderr[-500:])
                    row=dict(context=source+'-'+shape,mode=mode,case=case,exit=expected,path=paths,lake=lake)
                    if case=='valid' and shape=='full' and (root/'.config/mise/conf.d/reg-interface.toml').is_file():
                        execute(label+'-reg',root,dict(env,PATH=paths[0]+os.pathsep+env['PATH']),'lake -d Reg env true')
                        row['reg_exit']=0
                    cases.append(row)
                finally:
                    if case in ('empty','absent'):toolchain.write_bytes(raw)
                    if moved.exists():moved.rename(script)
            contexts.append(dict(context=source+'-'+shape,mode=mode,source=sha,controller=rev,tools=source_pin['version'],elan_key=key))
            print(tag,source_pin['version'],key,flush=True)
            (out/'partial.json').write_text(json.dumps(cases)+'\n')
assert len(contexts)==12 and len(cases)==48 and sum(r.get('reg_exit')==0 for r in cases)==3
for context in {r['context'] for r in contexts}:
    group=[r for r in contexts if r['context']==context]
    assert len({r['elan_key'] for r in group})==1
    for case in ('valid','empty','absent'):
        triple=[{k:v for k,v in r.items() if k!='mode'} for r in cases if r['case']==case and r['context']==context]
        assert len(triple)==3 and triple[0]==triple[1]==triple[2]
(out/'results.json').write_text(json.dumps(dict(base=base,head=head,contexts=contexts,cases=cases),indent=2)+'\n')
