"""Run the public old and independently installed miners on their Git worktrees."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil
import subprocess
import sys

host,historic,controls,out=map(lambda v:Path(v).resolve(),sys.argv[1:])
out.mkdir(parents=True,exist_ok=True)
data=json.loads((controls/'binding.json').read_bytes())
digest=lambda b:sha256(b).hexdigest()
def git(folder,*args):return subprocess.check_output(['git','-C',folder,*args])
def setup(path):
    path.mkdir(exist_ok=True,parents=True)
    return os.environ|{'MISE_DATA_DIR':str(path/'data'),'MISE_CACHE_DIR':str(path/'cache'),'MISE_STATE_DIR':str(path/'state'),
                       'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_QUIET':'1','PYTHONDONTWRITEBYTECODE':'1'}
scope=Path('tools/scripts/agent/openproblem')
candidate=scope/'candidate-mine.py'
active=host/'Meta/oeis-mining/mise.toml'
prior=host/'.config/mise/conf.d/oeis-readings.toml'
assert digest(active.read_bytes())==data['profile'] and digest(prior.read_bytes())==data['previous_profile']
suffix=' [--pages N] [--json] [--exclude A123456,A234567] QUERY ...'
command,=re.findall(r'`(mise -C Meta/oeis-mining exec http:trureturing-candidate-mine -- /usr/bin/env -C "\$PWD" trureturing-prereg-readings mine[^\x60]*)`',(host/'skills/autonomous-research/SKILL.md').read_text())
assert command==data['command']+suffix
assert git(host,'rev-parse','HEAD').decode().strip()==data['head']
assert git(historic,'rev-parse','HEAD').decode().strip()==data['historical']
cases={'both':['--json','--pages','1','id:A193649','id:A034693'],
       'duplicate':['--json','--pages','1','id:A193649','id:A034693','id:A034693'],
       'exclude':['--json','--pages','1','--exclude','a193649,a034693','id:A193649','id:A034693'],
       'invalid':['--pages','x','Q'],'zero':['--json','--pages','0','Q'],
       'all-refused':['--json','--pages','1','id:REFUSE'],'partial-refused':['--json','--pages','1','id:REFUSE','id:A193649']}
def run_cases(folder,stage,cmd,env):
    path=out/stage;path.mkdir(parents=True)
    result={}
    for name,args in cases.items():
        p=subprocess.run([*cmd,*args],cwd=folder,capture_output=True,env=env,timeout=135)
        (path/(name+'.stdout')).write_bytes(p.stdout);(path/(name+'.stderr')).write_bytes(p.stderr)
        expected={'invalid':2,'all-refused':3}.get(name,0)
        if name=='partial-refused':
            expected=0 if json.loads(p.stdout) else 3
        assert p.returncode==expected,(stage,name,p.returncode,p.stderr[-650:])
        result[name]={'exit':p.returncode,'stdout':digest(p.stdout)}
    assert result['both']==result['duplicate']
    return result
with TemporaryDirectory() as scratch:
    work=Path(scratch)
    install_env=setup(work)
    env=install_env.copy()
    prefix=['mise','-C',str(active.parent)]
    name='http:trureturing-candidate-mine'
    def install():
        subprocess.run([*prefix,'install',name],cwd=host,env=install_env,check=True)
        exe=Path(subprocess.check_output([*prefix,'which','--tool',name,'trureturing-prereg-readings'],cwd=host,env=install_env,text=True).strip())
        return digest(exe.read_bytes())
    current=install()
    assert current in data['release']['binaries'].values()
    cmd=[*prefix,'exec',name,'--','/usr/bin/env','-C',str(host),'trureturing-prereg-readings','mine']
    capture=controls/'captures'
    (capture/'bin/curl').chmod(0o755)
    env=env|{'PATH':str(capture/'bin')+os.pathsep+env['PATH'],'PYTHONPATH':str(capture)}
    assert not (host/'tools').exists() and not (host/scope).exists()
    vals={'historical':run_cases(historic,'historical',[sys.executable,str(historic/candidate)],env),
          'clean':run_cases(host,'clean',cmd,env)}
    assert data.get('retired') and not (host/'Meta/tools-release.json').exists()
    origin=data['aggregate_source']
    assert origin==data['aggregate_source']
    (host/scope).mkdir(parents=True)
    for f in ('candidate-mine.py','oeis-conjecture-scan.py','SCREENED-OUT.md'):
        body=subprocess.check_output(['gh','api','--allow-escape-sequences','-H','Accept: application/vnd.github.raw+json',
                f'repos/the-omega-institute/trureturing-tools/contents/{scope}/{f}?ref={origin}'])
        (host/scope/f).write_bytes(body)
    vals['original']=run_cases(host,'original',[sys.executable,str(host/candidate)],env)
    shutil.move(host/'tools',work/'withdrawn')
    config=active.read_bytes()
    active.write_text(prior.read_text().replace('http:trureturing-prereg-readings',name))
    old=install()
    assert old!=current
    rejected=subprocess.run([*cmd,'--json','id:A193649'],cwd=host,env=env,capture_output=True)
    assert rejected.returncode==2 and b'first argument must look like A123456' in rejected.stderr
    (out/'component-rollback.stderr').write_bytes(rejected.stderr)
    active.write_bytes(config);assert install()==current
    vals['restored']=run_cases(host,'restored',cmd,env)
    assert vals['clean']==vals['original']==vals['restored']
    assert all(v['stdout']==data['history_cases'][k]['stdout_sha256'] for k,v in vals['historical'].items())
    assert digest(prior.read_bytes())==data['previous_profile'] and not (host/'tools').exists()
    evidence={'head':data['head'],'historical':data['historical'],'profile':data['profile'],'current':current,
              'rollback':{'exit':rejected.returncode,'binary':old},'source':data['release']['source'],'states':vals}
    (out/'accepted.json').write_text(json.dumps(evidence,indent=2)+'\n')
