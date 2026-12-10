from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import json,os,shutil,subprocess,sys

historical,current,theories,control,out=[Path(x).resolve() for x in sys.argv[1:]]
spec=json.loads((control/'binding.json').read_bytes())
out.mkdir(parents=True,exist_ok=True)
def git(root,*args):return subprocess.check_output(['git','-C',root,*args],text=True).strip()
def sha(data):return sha256(data).hexdigest()
def run(args,root,env=None):return subprocess.run(args,cwd=root,env=os.environ|{'LC_ALL':'C'}|(env or {}),capture_output=True)
def save(prefix,result):
    dest=out/prefix;dest.parent.mkdir(parents=True,exist_ok=True)
    for key in ('stdout','stderr'):dest.with_suffix('.'+key).write_bytes(getattr(result,key))
    return dict(exit=result.returncode,stdout=sha(result.stdout),stderr=sha(result.stderr))
gids=('D5/S3/Analytic/GoldenEulerBeta.o5_beta_closed_form',
      'D5/S3/ObserverMemory/PrimePowerTensorTower.pi_kronecker_linear_equiv_tprod_single')
assert git(theories,'rev-parse','HEAD')==spec['theories']
assert git(historical,'rev-parse','HEAD')==spec['historical'] and git(current,'rev-parse','HEAD')==spec['host']
assert not (theories/'Golden').exists() and not (theories/'Blueprint').exists() and not (theories/'Meta/Digestion').exists()
script=control/'scribe_gap.sh'
assert sha(script.read_bytes())==spec['script']
records={}
for label,root in [('historic',historical),('current',current)]:
    state=root/'Golden/Frozen/state'
    actual=sorted(p.relative_to(state).as_posix().removesuffix('.lean.json') for p in state.rglob('*.lean.json') if p.is_file())
    missing=[p for p in actual if not (root/'Blueprint'/(p+'.scribe.cs')).is_file()]
    report=('\n'.join(missing)+('\n' if missing else '')).encode()
    sentinel=f'SCRIBE_GAP_OK frozen={len(actual)} missing={len(missing)}\n'.encode()
    direct=run(['bash',script,root],out)
    dest=out/(label+'-file.txt')
    listed=run(['bash',script,root,dest],out)
    observed={k:save(label+'/'+k,r) for k,r in [('stdout-list',direct),('file-list',listed)]}
    assert direct.returncode==listed.returncode==0 and not direct.stderr and not listed.stderr
    assert listed.stdout==sentinel and direct.stdout==report+sentinel and dest.read_bytes()==report
    if label=='historic':
        assert (len(actual),len(missing))==(3389,226),(len(actual),len(missing))
        assert 'D5/S3/Analytic/GoldenEulerBeta' in missing
        assert 'D5/S3/ObserverMemory/PrimePowerTensorTower' not in missing
    extracted=control/'installed.sh'
    assert sha(extracted.read_bytes())==spec['installed_script']
    second=run(['bash',extracted,root],out)
    assert second.returncode==direct.returncode and second.stdout==direct.stdout and second.stderr==direct.stderr
    observed['aggregate']=save(label+'/aggregate',second)
    records[label]=dict(frozen=len(actual),missing=len(missing),list=sha(report),cases=observed)
with TemporaryDirectory() as temp:
    scratch=Path(temp);folder=scratch/'sample';folder.mkdir()
    args=['bash',script]
    outcomes={}
    for name,target,code in [('usage',None,64),('bad',folder,65),('missing-state',folder,66),('missing-blueprint',folder,67),('empty-state',folder,68)]:
        if name=='missing-state':(folder/'.git').mkdir()
        if name=='missing-blueprint':(folder/'Golden/Frozen/state').mkdir(parents=True)
        if name=='empty-state':(folder/'Blueprint').mkdir()
        result=run(args+([target] if target else []),scratch)
        outcomes[name]=save('edges/'+name,result);assert result.returncode==code
    fake=scratch/'commands';fake.mkdir()
    f=fake/'find';f.write_text('#!/bin/sh\nexit 1\n');f.chmod(0o755)
    result=run(args+[folder],scratch,{'PATH':str(fake)+os.pathsep+os.environ['PATH']})
    outcomes['scan-error']=save('edges/scan-error',result)
    assert result.returncode==69 and b'SCRIBE_GAP_SCAN_FAILED' in result.stderr and not result.stdout
    # Check the owners which motivated the previous filter against the actual read-only owner preflight.
    atom='8809aecce9a7fa5c78e253e0263c46c2523e2c21175cbc3d4b86bb9dc8362138'
    table=scratch/'rows.tsv'
    main='https://github.com/the-omega-institute/trureturing.git';branch=spec['consumer_branch']
    base=git(theories,'ls-remote','--refs',main,'refs/heads/'+branch).split()[0]
    assert base==spec['consumer_sha']
    checks={}
    for name,targets,good in [('eligible',gids,True),('unresolved',(gids[0],gids[1]+'_missing'),False),('restored',gids,True)]:
        table.write_text(''.join(atom+'\t'+target+'\n' for target in targets))
        result=run(['make','cover-gid-check','ATOMS='+str(table),'TRUTH_BRANCH='+branch],theories)
        checks[name]=save('theories/'+name,result)
        lines=result.stdout.decode().splitlines()
        found=[line for line in lines if line.startswith(('OK ','BAD '))]
        assert len(found)==len(targets) and (result.returncode==0)==good,(found,result.stderr[-900:])
        assert 'OK '+gids[0] in found
        if good:assert 'OK '+gids[1] in found
        else:assert any(line.startswith('BAD '+targets[1]+' ') for line in found)
    assert git(theories,'ls-remote','--refs',main,'refs/heads/'+branch).split()[0]==base
    assert not git(theories,'status','--porcelain') and not (theories/'Blueprint').exists()
    (out/'accepted.json').write_text(json.dumps(dict(inputs=spec,original=records,errors=outcomes,preflight=checks),indent=2)+'\n')
