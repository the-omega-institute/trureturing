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
out=Path(e['RUNNER_TEMP'])/'publication-plan-toolchain'
out.mkdir()
base=e['PLAN_BASE']
head=e['PLAN_HEAD']
old_source=e['PLAN_HISTORY']
f='.github/actions/lean-publication-plan/action.yml'
pin='Meta/analysis-toolchain/mise.toml'
writers=['.github/workflows/ci-compiler-release-writer.yml','.github/workflows/ci-lean-module-publication.yml']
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
assert platform.machine()=='aarch64' and git(donor,'rev-parse','HEAD')==head and git(donor,'rev-parse','HEAD^')==base
assert set(git(donor,'diff','--name-only',base,head).splitlines())=={*writers,f}
baseline=yaml.safe_load(data(base,f))['runs']['steps']
toolname='Ensure the pinned Lean header parser is on PATH'
toolindex=baseline.index(step(baseline,toolname))
rows=[]
contexts=[]
for source,expected in [('current',base),('historical',old_source)]:
    work=root/source
    assert git(work,'rev-parse','HEAD')==expected
    ctl=work/'release-workflow'
    git(work,'clone','--quiet','--local','--no-checkout',str(donor),str(ctl))
    for mode,rev in [('original',base),('candidate',head),('rollback',base)]:
        prefix=source+'-'+mode
        patterns=[]
        for writer in writers:
            plan=yaml.safe_load(data(rev,writer))['jobs']['plan']
            assert plan['runs-on']=='ubuntu-24.04-arm'
            assert plan['env']['TRURETURING_REG_CONFIG_DIR'].endswith('/release-workflow/.config/mise/conf.d')
            checkout,=[s for s in plan['steps'] if s.get('with',{}).get('path')=='release-workflow']
            assert checkout['with']['ref']=='${{ github.workflow_sha }}' and checkout['with']['sparse-checkout-cone-mode'] is False
            patterns.append(checkout['with']['sparse-checkout'])
        assert patterns[0]==patterns[1]
        git(ctl,'sparse-checkout','set','--no-cone','--stdin',input=patterns[0])
        git(ctl,'checkout','--quiet','--detach',rev)
        assert (ctl/pin).is_file()==(mode=='candidate')
        steps=yaml.safe_load((ctl/f).read_text())['runs']['steps']
        assert steps[:toolindex]+steps[toolindex+1:]==baseline[:toolindex]+baseline[toolindex+1:]
        tool=steps[toolindex]
        assert tool['name']==toolname and steps[toolindex-1]['uses']=='actions/cache@v5'
        assert steps[toolindex-1]['with']['key']=="${{ steps.keys.outputs.elan_key || steps.historical_keys.outputs.elan_key }}"
        mat=steps[toolindex+1]
        assert mat['run']=='lake -d Reg env true' and mat['if']=="hashFiles('.config/mise/conf.d/reg-interface.toml') != ''"
        if mode=='original':
            reg=steps[0]
            assert reg['env']['MISE_OVERRIDE_CONFIG_FILENAMES']=='reg-interface.toml'
            run(work,'mise -C release-workflow/.config/mise/conf.d install',prefix+'-reg',{
                'MISE_OVERRIDE_CONFIG_FILENAMES':'reg-interface.toml','MISE_CEILING_PATHS':str(ctl/'.config/mise')})
            call(work,steps[1],prefix+'-tools')
        src_pin=json.loads((work/'Meta/tools-release.json').read_text())
        assert (work/'tools/.release-sha256').read_text().strip()==src_pin['sha256']
        route=call(work,step(steps,'source_tool'),prefix+'-route',{'WORKFLOW_SHA':rev})[2]['route']
        assert route==('pinned' if source=='current' else 'historical'),route
        cache=call(work,step(steps,'keys' if route=='pinned' else 'historical_keys'),prefix+'-keys')[2]
        assert cache['elan_key']
        cfg=work/'lean-toolchain'
        bundled=work/'tools/scripts/workflow/install-lean-toolchain.sh'
        before=cfg.read_bytes()
        store=bundled.with_name(bundled.name+'.fixture')
        for kind in ['valid','empty','missing','retired-installer']:
            try:
                if kind=='empty':cfg.write_bytes(b'')
                elif kind=='missing':cfg.unlink()
                elif kind=='retired-installer':bundled.rename(store)
                p,paths,_=call(work,tool,prefix+'-'+kind,check=False)
                lake=[x for x in p.stdout.decode().splitlines() if x.startswith('Lake version')]
                code=(0 if kind=='valid' else 1) if kind!='retired-installer' else (0 if mode=='candidate' else 127)
                assert p.returncode==code,(prefix,kind,p.returncode,p.stderr[-1000:])
                assert len(paths)==len(lake)==int(code==0),(paths,lake)
                rows.append(dict(source=source,mode=mode,case=kind,exit=code,path=paths,lake=lake))
            finally:
                if kind in ('empty','missing'):cfg.write_bytes(before)
                elif kind=='retired-installer':store.rename(bundled)
        has_reg=(work/'.config/mise/conf.d/reg-interface.toml').is_file()
        assert has_reg==(source=='current')
        if has_reg:
            bindir=next(r for r in rows if r['source']==source and r['mode']==mode and r['case']=='valid')['path'][0]
            call(work,mat,prefix+'-materialize',{'PATH':bindir+':'+os.environ['PATH']})
        contexts.append(dict(source=source,mode=mode,sha=expected,controller=rev,route=route,elan_key=cache['elan_key'],reg=has_reg,archive=src_pin['sha256'],caller_sparse=patterns[0].splitlines()))
        (out/'context.json').write_text(json.dumps(contexts,indent=2)+'\n')
        (out/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
        print(source,mode,route,cache['elan_key'],has_reg,flush=True)
for source in ['current','historical']:
    for case in ['valid','empty','missing']:
        cases=[(r['exit'],r['path'],r['lake']) for r in rows if r['source']==source and r['case']==case]
        assert len(cases)==3 and cases[0]==cases[1]==cases[2]
    assert len({x['elan_key'] for x in contexts if x['source']==source})==1
    ok=next(r for r in rows if r['source']==source and r['case']=='valid')
    free=next(r for r in rows if r['source']==source and r['case']=='retired-installer' and r['mode']=='candidate')
    assert (ok['path'],ok['lake'])==(free['path'],free['lake'])
