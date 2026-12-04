"""Provision the host's independently pinned Lean toolchain and rerun the retirement diff."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir()
repo=Path.cwd()
sha=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert sha==os.environ['TEST_HOST_CANDIDATE']
assert not subprocess.check_output(['git','status','--porcelain'])
def aggregate():
    return {'tools':Path('tools').exists(),'pin':Path('Meta/tools-release.json').exists(),
            'archives':sorted(str(p) for p in Path('build/tools-releases').glob('*.tar.gz'))}
def run(name,argv):
    with (out/(name+'.out')).open('wb') as stdout,(out/(name+'.err')).open('wb') as stderr:
        result=subprocess.run(argv,stdout=stdout,stderr=stderr)
    return dict(code=result.returncode,argv=argv,after=aggregate())

state={'head':sha,'start':aggregate(),'lean_toolchain':Path('lean-toolchain').read_text().strip(),
       'profile_sha256':hashlib.sha256(Path('Meta/analysis-toolchain/mise.toml').read_bytes()).hexdigest()}
def save(): (out/'results.json').write_text(json.dumps(state,indent=2)+'\n')
assert state['start']=={'tools':False,'pin':False,'archives':[]}
state['restored_dependencies']={'project_oleans':len(list(Path('.lake/build').rglob('*.olean'))),'mathlib_oleans':len(list(Path('.lake/packages/mathlib').rglob('*.olean')))}
save()
assert state['restored_dependencies']['project_oleans']==0
state['provision']=run('provision',['mise','-C','Meta/analysis-toolchain','exec','http:trureturing-lean-toolchain','http:elan-init','--',
                                  '/usr/bin/env','-C',str(repo),'trureturing-lean-toolchain','lean-toolchain'])
save()
if state['provision']['code']: raise SystemExit(state['provision']['code'])
elan_bin=Path(os.environ.get('ELAN_HOME',str(Path.home()/'.elan')))/'bin'
reg=open('Reg/lake-manifest.json').read()
interface,=[p for p in json.loads(reg)['packages'] if p['name']=='leanInspectorInterface']
assert interface['type']=='git'
workspace=Path('Reg')/json.loads(reg)['packagesDir']/interface['name']/interface['subDir']
state['interface']={'expected_revision':interface['rev'],'relative_path':str(workspace),'present_before':workspace.is_dir()}
state['reg-resolution']=run('reg-resolution',[str(elan_bin/'lake'),'-d','Reg','env','true'])
state['interface']['present_after']=workspace.is_dir()
if workspace.is_dir():
    state['interface']['actual_revision']=subprocess.check_output(['git','-C',workspace,'rev-parse','HEAD'],text=True).strip()
    assert state['interface']['actual_revision']==interface['rev']
save()
if state['reg-resolution']['code']:raise SystemExit(state['reg-resolution']['code'])
state['plan']=run('plan',['make','gate-plan','BASE=HEAD^'])
state['test']=run('test',['make','test','BASE=HEAD'])
save()
state['gate']=run('gate',['make','gate','BASE=HEAD^'])
state['gate']['checks']=[json.loads(line[9:]) for line in (out/'gate.out').read_bytes().splitlines() if line.startswith(b'CI_CHECK ')]
save()
print(json.dumps(state,indent=2))
raise SystemExit(state['gate']['code'])
