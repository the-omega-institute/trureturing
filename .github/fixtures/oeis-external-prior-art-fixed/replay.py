from hashlib import sha256
from pathlib import Path
import json
import os
import subprocess
import sys

def exercise(area,native,original,out,command=None,environment=None):
    out.mkdir(exist_ok=True)
    inputs=json.loads((area/'capture.json').read_bytes())
    for desc in inputs['corpora'].values():
        assert sha256((area/desc['filename']).read_bytes()).hexdigest()==desc['sha256']
    assert sha256(original.read_bytes()).hexdigest()==inputs['legacy_sha256']
    cases=[
        ('operator','full',inputs['arguments'],3),('fibonacci','full',[' a000045 '],3),
        ('conjecture','full',['A100434'],3),('outside','full',['A397349'],0),
        ('prereg','full',['A248183'],0),('dispatch','full',['A227721'],3),
        ('bad','full',['A000045','not-an-anum'],2),('usage','full',[],2)]
    cases.extend((mode,mode,['A397349'],2) for mode in ['empty-branch','truncated','transport','shape','layout'])
    results={}
    for label,mode,args,code in cases:
        base=environment or os.environ
        env=dict(base,PATH=str(area/'bin')+os.pathsep+base['PATH'],OEIS_TREE_SNAPSHOTS=str(area),OEIS_TREE_CASE=mode)
        captured={}
        for key,prefix in [('original',[sys.executable,original]),('native',command or [native,'prior-art'])]:
            val=subprocess.run([*prefix,*args],env=env,capture_output=True)
            for suffix,data in [('stdout',val.stdout),('stderr',val.stderr)]:
                (out/f'{label}-{key}.{suffix}').write_bytes(data)
            assert val.returncode==code,(label,key,val.stderr,val.returncode)
            captured[key]=(val.stdout,val.stderr)
        assert captured['native'][0]==captured['original'][0]
        expected=captured['original'][1]
        if label=='usage':
            expected=expected.replace(b'oeis-prior-art.py <',b'trureturing-prereg-readings prior-art <')
        assert captured['native'][1]==expected,(label,captured)
        results[label]=dict(args=args,exit=code,stdout=sha256(captured['native'][0]).hexdigest(),stderr=sha256(captured['native'][1]).hexdigest())
    assert results['operator']['stdout']==inputs['real']['stdout_sha256']
    assert b'Sequencelib/Synthetic/A227/A227721.lean' in (out/'dispatch-native.stdout').read_bytes()
    assert b'NO SIGNAL' in (out/'outside-native.stdout').read_bytes()
    (out/'accepted.json').write_text(json.dumps(results,indent=2)+'\n')
    return results
if __name__=='__main__':
    a=Path(__file__).resolve().parent
    print(len(exercise(a,Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve() if len(sys.argv)>2 else a/'oeis-prior-art.py',
                       Path(sys.argv[3]).resolve() if len(sys.argv)>3 else a/'native')))
