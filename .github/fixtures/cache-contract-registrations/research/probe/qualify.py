from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess
import sys
from replay import exercise

host,historic,controls,out=[Path(p).resolve() for p in sys.argv[1:]]
out.mkdir(parents=True,exist_ok=True)
data=json.loads((controls/'binding.json').read_bytes())
capture=json.loads((controls/'capture.json').read_bytes())
def digest(body):return sha256(body).hexdigest()
def git(folder,*args):return subprocess.check_output(['git','-C',folder,*args]).decode().strip()
assert git(host,'rev-parse','HEAD')==data['head'] and git(historic,'rev-parse','HEAD')==data['historical']
original=historic/'tools/scripts/agent/oeis-prior-art.py'
assert digest(original.read_bytes())==capture['legacy_sha256']
active=host/'Meta/oeis-prior-art/mise.toml'
prior=host/'Meta/oeis-mining/mise.toml'
assert digest(active.read_bytes())==data['profile'] and digest(prior.read_bytes())==data['previous_profile']
guide=(host/'skills/autonomous-research/SKILL.md').read_text()
cmd,=re.findall(r'`(mise -C Meta/oeis-prior-art [^`]+)`',guide)
assert cmd==data['command']+' A123456 [A234567 ...]'
for repo,desc in capture['corpora'].items():
    body=subprocess.check_output(['gh','api','repos/'+repo+'/git/trees/'+desc['tree']+'?recursive=1'])
    assert digest(body)==desc['sha256']
    (controls/desc['filename']).write_bytes(body)
(controls/'bin/gh').chmod(0o755)
os.chdir(host)
with TemporaryDirectory() as temp:
    work=Path(temp)
    env=dict(os.environ,MISE_DATA_DIR=str(work/'data'),MISE_CACHE_DIR=str(work/'cache'),MISE_STATE_DIR=str(work/'state'),
             MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_QUIET='1',PYTHONDONTWRITEBYTECODE='1')
    tool='http:trureturing-external-prior-art'
    prefix=['mise','-C','Meta/oeis-prior-art']
    def install():
        subprocess.run([*prefix,'install',tool],env=env,check=True)
        exe=Path(subprocess.check_output([*prefix,'which','--tool',tool,'trureturing-prereg-readings'],env=env,text=True).strip())
        return exe,digest(exe.read_bytes())
    exe,current=install();assert current in data['release']['binaries'].values()
    command=[*prefix,'exec',tool,'--','/usr/bin/env','-C',str(host),'trureturing-prereg-readings','prior-art']
    assert not (host/'tools').exists()
    clean=exercise(controls,exe,original,out/'clean',command,env)
    config=active.read_bytes()
    active.write_text(prior.read_text().replace('http:trureturing-candidate-mine',tool))
    _,rollback=install();assert current!=rollback
    refused=subprocess.run([*command,'A000045'],env=env,capture_output=True)
    assert refused.returncode==2 and b'first argument must look like A123456' in refused.stderr
    (out/'component-rollback.stderr').write_bytes(refused.stderr)
    active.write_bytes(config);assert install()==(exe,current)
    restored=exercise(controls,exe,original,out/'restored',command,env)
    assert restored==clean==data['cases']
    assert not (host/'tools').exists() and not git(host,'status','--porcelain')
    evidence={'head':data['head'],'historical':data['historical'],'profile':data['profile'],'current':current,'source':data['release']['source'],
              'rollback':{'exit':refused.returncode,'binary':rollback,'stderr':digest(refused.stderr)},'states':{'clean':clean,'restored':restored}}
    (out/'accepted.json').write_text(json.dumps(evidence,indent=2)+'\n')
