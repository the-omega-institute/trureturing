from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import math
import os
import shlex
import shutil
import subprocess
import sys

host, history, fixtures, output = [Path(x).resolve() for x in sys.argv[1:]]
output.mkdir(parents=True,exist_ok=True)
spec = json.loads((fixtures/'binding.json').read_bytes())
env = os.environ | {'PYTHONDONTWRITEBYTECODE':'1','OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','VECLIB_MAXIMUM_THREADS':'1'}
def digest(data):
    return sha256(data).hexdigest()
def git(folder,*args):
    return subprocess.check_output(['git','-C',folder,*args],text=True).strip()
def execute(args, cwd, *, input=None):
    return subprocess.run(args, cwd=cwd, env=env, input=input, capture_output=True,timeout=720)
def dump(label, run):
    target=output/label
    target.parent.mkdir(parents=True,exist_ok=True)
    for suffix,data in [('stdout',run.stdout),('stderr',run.stderr)]:
        target.with_suffix('.'+suffix).write_bytes(data)
    return {'exit':run.returncode,'stdout':digest(run.stdout),'stderr':digest(run.stderr)}
def compare(result, baseline):
    expected = set(baseline)-{'verification_runtime','verified_utc','runtime','utc'}
    # The certificate also records environment-dependent runtime metadata outside the scientific report.
    assert set(result)==set(spec['report_keys'])
    assert expected.issuperset(result)
    assert result['full_words']==65536 and result['legal_words']==840 and result['seconds']>=0
    distances=[]
    for key,v in result.items():
        if key in ('method','seconds'):continue
        old=baseline[key]
        if isinstance(v,list):
            assert len(v)==len(old)
            if key=='target_overlap_vector':
                distances.extend(abs(a-b) for a,b in zip(v,old))
            else:
                assert v==old,key
        elif isinstance(v,float):distances.append(abs(v-old))
        else:assert v==old,key
    assert all(math.isfinite(delta) and delta<=1e-10 for delta in distances)
    return max(distances)
assert git(host,'rev-parse','HEAD')==spec['head']
assert git(history,'rev-parse','HEAD')==spec['historical']
assert not git(host,'status','--porcelain') and not (host/'tools').exists()
assert not git(history,'status','--porcelain') and not (history/'tools').exists()
assert json.loads((history/'Meta/tools-release.json').read_bytes())==spec['pin']
with TemporaryDirectory(prefix='certificate readings ') as scratch:
    base=Path(scratch)
    env.update(MISE_TRUSTED_CONFIG_PATHS=str(host)+os.pathsep+str(history),MISE_DATA_DIR=str(base/'data'),
               MISE_STATE_DIR=str(base/'state'),MISE_CACHE_DIR=str(base/'cache'),MISE_QUIET='1')
    archive=base/'trureturing-tools.tar.gz'
    with archive.open('wb') as dest:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
                        'repos/the-omega-institute/trureturing-tools/releases/assets/'+str(spec['asset'])],stdout=dest,env=env,check=True)
    assert digest(archive.read_bytes())==spec['pin']['sha256']
    installed=execute([sys.executable,'-I','-B',history/'.github/scripts/install-tools.py','--archive',archive],history)
    installation=dump('original/installer',installed)
    assert installed.returncode==0,installed.stderr.decode()[-1000:]
    assert (history/'tools/.release-sha256').read_text().strip()==spec['pin']['sha256']
    cert_dir=Path('Evidence/D5/S3/Quantum')
    prefix=spec['command']
    corruption=base/'damaged certificate.json'
    def original_case(original, target):
        header,body=original['reproduction']['command'].split("<<'PYTHON'\n")
        assert header=='python3 -B - REPOSITORY_ROOT RESULT_JSON '
        assert body.endswith('\nPYTHON')
        return execute([sys.executable,'-B','-',history,target],base,input=body.removesuffix('PYTHON').encode())
    def current_case(active, target):
        command=active['reproduction']['command']
        assert command==prefix
        args=[arg.replace('REPOSITORY_ROOT',str(host)).replace('RESULT_JSON',str(target)) for arg in shlex.split(command)]
        return execute(args,base)
    def replay(stage, expected_rejection):
        outcomes={}
        for name,known in spec['files'].items():
            before=history/cert_dir/name
            after=host/cert_dir/name
            assert digest(before.read_bytes())==known['historic_sha256']
            original=json.loads(before.read_bytes());active=json.loads(after.read_bytes())
            assert original|{'reproduction':active['reproduction']}==active
            target=before if stage=='original' else after
            call=original_case if stage=='original' else current_case
            record=original if stage=='original' else active
            result=call(record,target)
            evidence=dump(f'{stage}/{name}.reading',result)
            assert result.returncode==0,(name,result.stderr)
            data=json.loads(result.stdout)
            evidence['max_error']=compare(data,original['verification']['result'])
            outcomes[name]=evidence
        # The selected unmodified arrays passed above. Changing one scalar must invalidate their stored digest.
        item=json.loads(target.read_bytes())
        item['tensors']['initial'][0]+=1
        corruption.write_text(json.dumps(item))
        result=call(record,corruption)
        outcomes['corrupt']=dump(stage+'/damaged',result)
        assert result.returncode==expected_rejection and not result.stdout
        assert (b'AssertionError' if stage=='original' else b'SHA-256') in result.stderr
        return outcomes
    active=host/'Meta/gpu5040-replay/mise.toml'
    current=active.read_bytes()
    assert digest(current)==spec['profile']
    def install(release):
        mise=shutil.which('mise')
        args=[mise,'-C',str(active.parent)]
        result=execute(args+['install','http:trureturing-gpu5040-replay'],base)
        assert result.returncode==0,result.stderr
        exe=Path(execute(args+['which','--tool','http:trureturing-gpu5040-replay','trureturing-gpu5040-replay'],base).stdout.decode().strip())
        actual=digest(exe.read_bytes())
        assert actual in release['binaries'].values()
        return actual
    states={'original':replay('original',1)}
    binaries={'selected':install(spec['release'])}
    states['selected']=replay('selected',1)
    active.write_text(spec['rollback_profile'])
    assert git(host,'diff','--name-only')=='Meta/gpu5040-replay/mise.toml'
    binaries['rollback']=install(spec['previous'])
    assert binaries['rollback']!=binaries['selected']
    states['rollback']=replay('rollback',2)
    active.write_bytes(current)
    binaries['restored']=install(spec['release'])
    states['restored']=replay('restored',1)
    assert binaries['restored']==binaries['selected']
    for name in spec['files']:
        def scientific(stage):
            a=json.loads((output/stage/(name+'.stdout')).read_bytes())
            del a['seconds']
            return a
        assert scientific('selected')==scientific('restored')==scientific('rollback')
    assert not (host/'tools').exists() and not git(host,'status','--porcelain') and not git(history,'status','--porcelain')
    (output/'accepted.json').write_text(json.dumps(dict(head=spec['head'],states=states,binaries=binaries,installer=installation,pin=spec['pin']),indent=2)+'\n')
