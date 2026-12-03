"""Exercise the two publisher checkout layouts and the source-specific preflight."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess
import yaml

e=os.environ
root=Path(e['GITHUB_WORKSPACE'])
donor=root/'publisher'
out=Path(e['RUNNER_TEMP'])/'module-recover-toolchain'
out.mkdir()
base=e['PLAN_BASE']
head=e['PLAN_HEAD']
old_source=e['PLAN_HISTORY']
pre=e['PRE_REG']
f='.github/workflows/ci-lean-module-verify.yml'
pin='Meta/analysis-toolchain/mise.toml'
def git(w,*args,**kw):
    return subprocess.check_output(['git','-C',str(w),*args],text=True,**kw).strip()
def data(sha,p):
    return subprocess.check_output(['git','-C',donor,'show',sha+':'+p],text=True)
def step(steps,name):
    item,=[x for x in steps if x.get('name')==name or x.get('id')==name]
    return item
def github_outputs(text):
    result={}
    lines=iter(text.splitlines())
    for line in lines:
        if '<<' in line and ('=' not in line or line.index('<<')<line.index('=')):
            key,delimiter=line.split('<<',1)
            collected=[]
            for value in lines:
                if value==delimiter:break
                collected.append(value)
            else:raise ValueError('missing delimiter for '+key)
            result[key]='\n'.join(collected)
        else:
            key,value=line.split('=',1)
            result[key]=value
    return result
def run(work,script,label,extra=None,check=True):
    path=out/(label+'.path')
    output=out/(label+'.outputs')
    env=dict(os.environ,GITHUB_PATH=str(path),GITHUB_OUTPUT=str(output),GITHUB_WORKSPACE=str(work),
             TRURETURING_REG_CONFIG_DIR=str(work/'release-workflow/.config/mise/conf.d'),MISE_TRUSTED_CONFIG_PATHS=str(work))
    env.update(extra or {})
    p=subprocess.run(['bash','-e','-o','pipefail','-c',script],cwd=work,env=env,capture_output=True)
    (out/(label+'.stdout')).write_bytes(p.stdout)
    (out/(label+'.stderr')).write_bytes(p.stderr)
    if check and p.returncode:raise RuntimeError((label,p.returncode,p.stderr.decode(errors='replace')[-2500:]))
    return p,[*path.read_text().splitlines()] if path.exists() else [],github_outputs(output.read_text()) if output.exists() else {}
def call(work,s,label,extra=None,**kw):
    env={k:v for k,v in s.get('env',{}).items() if '${{' not in v}
    return run(work,s['run'],label,env | dict(extra or {}),**kw)
def observed_inputs(source,entry,mode,typ,pin_only=False):
    before=git(source,'rev-parse','HEAD')
    w=out.parent/('recover-optional-'+before[:12])
    if not w.exists():
        w.mkdir()
        git(w,'init','--quiet')
        git(w,'fetch','--quiet','--no-tags','--depth=1',str(source),before)
        git(w,'sparse-checkout','set','--cone','.github/actions/lean-cache-shards','Meta/analysis-toolchain','Meta/publication-job-checkout','.config/mise')
        git(w,'checkout','--quiet','--detach',before)
    assert git(w,'rev-parse','HEAD')==before and (w/'.git').is_dir()
    target=pin if pin_only else ('README.md' if typ=='miss' else '.github/actions/lean-cache-shards/action.yml')
    file=w/target
    previous=file.read_bytes()
    try:
        file.write_bytes(previous+b'\n')
        git(w,'add','--',target)
        git(w,'-c','user.name=Fixture','-c','user.email=fixture@localhost','-c','commit.gpgsign=false','commit','--quiet','-m','Exercise the publication verification path selection')
        pushed=git(w,'rev-parse','HEAD')
        p,_,values=call(w,entry,mode+'-entry',{'GITHUB_EVENT_NAME':'push','GITHUB_SHA':pushed,'CI_PUSH_BEFORE':before})
        return values['hit']=='true'
    finally:
        git(w,'checkout','--quiet','--detach',before)
def checkout_controller(work,needed,rev,patterns):
    ctl=work/'release-workflow'
    if not needed:
        assert not ctl.exists()
        return
    if not ctl.exists():git(work,'clone','--quiet','--local','--no-checkout',str(donor),str(ctl))
    git(ctl,'sparse-checkout','set','--no-cone','--stdin',input=patterns)
    git(ctl,'checkout','--quiet','--detach',rev)
def ensure_tools(work,steps,exact,label):
    ctl=work/'release-workflow'
    if (ctl/'.config/mise/conf.d/reg-interface.toml').is_file():
        reg,=[x for x in steps if x.get('env',{}).get('MISE_OVERRIDE_CONFIG_FILENAMES')=='reg-interface.toml']
        run(work,'mise -C '+reg['with']['working_directory']+' install',label+'-reg',{'MISE_OVERRIDE_CONFIG_FILENAMES':'reg-interface.toml','MISE_CEILING_PATHS':str(ctl/'.config/mise')})
    command='bash release-workflow/.github/scripts/install-release-tools.sh' if exact else 'python3 .github/scripts/install-tools.py'
    installer,=[s for s in steps if s.get('run')==command]
    call(work,installer,label+'-install')
    release=json.loads((work/'Meta/tools-release.json').read_text())
    assert (work/'tools/.release-sha256').read_text().strip()==release['sha256']
    return release['sha256']
def toolcases(work,tool,config,prefix,layout,mode):
    cfg=work/'lean-toolchain'
    before=cfg.read_bytes()
    script=work/'tools/scripts/workflow/install-lean-toolchain.sh'
    saved=script.with_suffix('.fixture-save')
    measured=[]
    for case in ['valid','empty','missing','retired']:
        try:
            if case=='empty':cfg.write_bytes(b'')
            elif case=='missing':cfg.unlink()
            elif case=='retired':script.rename(saved)
            p,paths,_=call(work,tool,prefix+'-'+case,{'TOOLCHAIN_CONFIG':config},check=False)
            lake=[x for x in p.stdout.decode().splitlines() if x.startswith('Lake version')]
            expected=0 if case=='valid' or (case=='retired' and mode=='candidate') else (127 if case=='retired' else 1)
            assert p.returncode==expected,(prefix,case,expected,p.returncode,p.stderr)
            assert len(paths)==len(lake)==int(expected==0),(paths,lake)
            measured.append(dict(layout=layout,mode=mode,case=case,exit=p.returncode,path=paths,lake=lake))
        finally:
            if case in ('empty','missing'):cfg.write_bytes(before)
            elif case=='retired':saved.rename(script)
    return measured

assert platform.machine()=='aarch64' and git(donor,'rev-parse','HEAD')==head and git(donor,'rev-parse','HEAD^')==base
assert git(donor,'diff','--name-only',base,head)==f
toolguard="inputs.exact || steps.entry.outputs.hit == 'true'"
rows=[];contexts=[];selections=[]
for layout,dirname,sha,exact in [('exact-current','current',base,True),('exact-historical','historical',old_source,True),('hit-current','current',base,False),('hit-pre-reg','pre-reg',pre,False)]:
    work=root/dirname
    assert git(work,'rev-parse','HEAD')==sha
    hasreg=(work/'.config/mise/conf.d/reg-interface.toml').is_file()
    needctl=exact or hasreg
    for mode,rev in [('original',base),('candidate',head),('rollback',base)]:
        job=yaml.safe_load(data(rev,f))['jobs']['recover']
        steps=job['steps']
        srccheck,ctlcheckout=[s for s in steps if s.get('uses')=='actions/checkout@v5']
        assert srccheck['with']['ref']=='${{ inputs.source }}' and ctlcheckout['with']['ref']=='${{ github.workflow_sha }}'
        assert ctlcheckout['if']=="inputs.exact || hashFiles('.config/mise/conf.d/reg-interface.toml') != ''"
        checkout_controller(work,needctl,rev,ctlcheckout['with']['sparse-checkout'])
        if needctl:assert (work/'release-workflow'/pin).exists()==(mode=='candidate')
        prefix=layout+'-'+mode
        if mode=='original':asset=ensure_tools(work,steps,exact,prefix)
        entry=step(steps,'entry')
        if not exact:
            for kind in ['hit','miss','pin']:
                hit=observed_inputs(work,entry,prefix+'-'+kind,kind,pin_only=kind=='pin')
                expected=kind=='hit' or (kind=='pin' and mode=='candidate')
                selections.append(dict(layout=layout,mode=mode,change=kind,hit=hit))
                assert hit==expected,(layout,mode,kind,hit)
        selection=step(steps,'source_tool')
        assert selection['if']==toolguard
        selector=('release-workflow/' if exact else '')+'Meta/source-tool-route'
        _,_,res=call(work,selection,prefix+'-route',{'EXACT':str(exact).lower(),'SELECTOR':selector})
        route=res['route'];assert route==('historical' if layout=='exact-historical' else 'pinned'),(layout,route)
        keys=call(work,step(steps,'historical_keys' if route=='historical' else 'keys'),prefix+'-keys')[2]
        index,=[idx for idx,s in enumerate(steps) if 'lean-toolchain --github-path' in s.get('run','')]
        tool=steps[index]
        assert tool['if']==steps[index-1]['if']==steps[index+1]['if']==toolguard
        assert steps[index-1]['uses']==steps[index+1]['uses']=='actions/cache/restore@v5' and steps[index-1]['with']['path']=='~/.elan'
        assert steps[index+1]['id']=='dependency'
        config=('release-workflow/' if exact else '')+'Meta/analysis-toolchain'
        if mode=='candidate':
            expr="${{ inputs.exact && 'release-workflow/Meta/analysis-toolchain' || 'Meta/analysis-toolchain' }}"
            assert tool['env']['TOOLCHAIN_CONFIG']==expr and (work/config/'mise.toml').is_file()
        batch=toolcases(work,tool,config,prefix,layout,mode);rows.extend(batch)
        mat=step(steps,'Resolve the Reg interface for the recovery source')
        assert mat['if']=="(inputs.exact || steps.entry.outputs.hit == 'true') && hashFiles('.config/mise/conf.d/reg-interface.toml') != ''"
        if hasreg:call(work,mat,prefix+'-materialize',{'PATH':batch[0]['path'][0]+':'+os.environ['PATH']})
        contexts.append(dict(layout=layout,mode=mode,source=sha,exact=exact,controller=needctl,route=route,reg=hasreg,asset=asset,elan_key=keys['elan_key']))
        for file,payload in [('results',rows),('contexts',contexts),('selections',selections)]: (out/(file+'.json')).write_text(json.dumps(payload,indent=2)+'\n')
        print(prefix,route,hasreg,flush=True)
for layout in {r['layout'] for r in rows}:
    for case in ('valid','empty','missing'):
        obs=[(r['exit'],r['path'],r['lake']) for r in rows if (r['layout'],r['case'])==(layout,case)]
        assert len(obs)==3 and obs[0]==obs[1]==obs[2]
    assert len({c['elan_key'] for c in contexts if c['layout']==layout})==1
assert (len(rows),len(contexts),len(selections))==(48,12,18)
