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
state['provision']=run('provision',['mise','-C','Meta/analysis-toolchain','exec','http:trureturing-lean-toolchain','http:elan-init','--',
                                  '/usr/bin/env','-C',str(repo),'trureturing-lean-toolchain','lean-toolchain'])
save()
if state['provision']['code']: raise SystemExit(state['provision']['code'])
state['plan']=run('plan',['make','gate-plan','BASE=HEAD^'])
state['test']=run('test',['make','test','BASE=HEAD'])
save()
state['gate']=run('gate',['make','gate','BASE=HEAD^'])
state['gate']['checks']=[json.loads(line[9:]) for line in (out/'gate.out').read_bytes().splitlines() if line.startswith(b'CI_CHECK ')]
save()
print(json.dumps(state,indent=2))
raise SystemExit(state['gate']['code'])
