"""Run actual public gates on the unchanged retirement checkout, retaining every raw outcome."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir()
head=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert head==os.environ['TEST_HOST_CANDIDATE']
assert subprocess.check_output(['git','status','--porcelain'])==b''
def inventory():
    return {'tools':Path('tools').is_dir(),'pin':Path('Meta/tools-release.json').exists(),
            'archives':sorted(p.name for p in Path('build/tools-releases').glob('*.tar.gz'))}
def save(obj):
    (out/'results.json').write_text(json.dumps(obj,indent=2)+'\n')
report={'head':head,'start':inventory(),'runs':{}}
assert report['start']=={'tools':False,'pin':False,'archives':[]}
save(report)
for case,args in [('clean-gate',['make','gate','BASE=HEAD']),('clean-test',['make','test','BASE=HEAD']),
                  ('retirement-plan',['make','gate-plan','BASE=HEAD^']),('retirement-gate',['make','gate','BASE=HEAD^'])]:
    with (out/(case+'.stdout')).open('wb') as stdout,(out/(case+'.stderr')).open('wb') as stderr:
        proc=subprocess.run(args,stdout=stdout,stderr=stderr)
    receipts=[]
    for line in (out/(case+'.stdout')).read_bytes().splitlines():
        if line.startswith((b'CI_CHECK ',b'CI_LOCAL ')):receipts.append(json.loads(line.split(b' ',1)[1]))
    report['runs'][case]={'args':args,'exit':proc.returncode,'receipts':receipts,'after':inventory()}
    save(report)
    print(case,proc.returncode,report['runs'][case]['after'],flush=True)
raise SystemExit(any(x['exit'] for x in report['runs'].values()))
