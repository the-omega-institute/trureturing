from hashlib import sha256
from pathlib import Path
import ast
import json
import os
import re
import subprocess
import tarfile

root = Path.cwd()
p = Path(__file__).resolve().parent
binding = json.loads((p/'slab_bind.json').read_bytes())
temp = Path(os.environ['RUNNER_TEMP'])
out = temp/'cache-contract-registrations'
out.mkdir()
download = temp/'prime-slab-tools.tar.gz'
with download.open('wb') as stream:
    subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
                    'repos/the-omega-institute/trureturing-tools/releases/assets/'+str(binding['asset'])],stdout=stream,check=True)
assert sha256(download.read_bytes()).hexdigest()==binding['archive']
old = root/'historical'
assert subprocess.check_output(['git','-C',old,'rev-parse','HEAD'],text=True).strip()==binding['historical']
new = root/'issued'
with tarfile.open(download) as archive:
    for path, expected in binding['members'].items():
        blob = archive.extractfile(path).read()
        assert sha256(blob).hexdigest()==expected
        target = new/path
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(blob)
suites = {'prime-slab-cpu-test':'tools/scripts/agent/prime_slabs/test_cpu.py','prime-slab-test':'tools/scripts/agent/test_prime_slab_search.py'}
results = {}
for label, project in [('author',old),('issued',new)]:
    state = temp/('prime-slab-tests-'+label)
    state.mkdir()
    env = os.environ|{'XDG_STATE_HOME':str(state)}
    runs = {}
    for name in (*suites,'prime-slab-cpu-mutation-test','prime-slab-mutation-test'):
        command=['make','--no-print-directory','-C','tools',name,'SLAB_STATE='+str(state)]
        result = subprocess.run(command,cwd=project,env=env,capture_output=True,timeout=2400)
        (out/(label+'-'+name+'.stdout')).write_bytes(result.stdout)
        (out/(label+'-'+name+'.stderr')).write_bytes(result.stderr)
        print(label,name,result.returncode,flush=True)
        assert result.returncode==0,(project,name,result.stderr[-2000:],result.stdout[-800:])
        if name in suites:
            tree=ast.parse((project/suites[name]).read_bytes())
            tests=sorted(c.name+'.'+f.name for c in tree.body if isinstance(c,ast.ClassDef) for f in c.body if isinstance(f,ast.FunctionDef) and f.name.startswith('test_'))
            log=result.stderr.decode()
            assert re.search(r'^OK$',log,re.M) and re.search(rf'Ran {len(tests)} tests?',log) and not re.search(r'^OK \(',log,re.M),log[-500:]
            runs[name]={'passed':tests}
        elif name=='prime-slab-cpu-mutation-test':
            records=[json.loads(line) for line in result.stdout.decode().splitlines() if line.startswith('{')]
            assert records[-1]['mutation_exit']==1 and records[-1]['restored_exit']==0
            runs[name]={'expected_red':records[0]['expected_red'],'actual_red':records[-1]['actual_red']}
            assert runs[name]['expected_red']==runs[name]['actual_red']
        else:
            msg=json.loads(next(l for l in reversed(result.stdout.decode().splitlines()) if l.startswith('{')))
            assert msg['passed']
            receipt=json.loads(Path(msg['artifact']).read_bytes())
            assert len(receipt['results'])==msg['mutations']
            for item in receipt['results']:
                assert item['passed'] and item['restored'] and item['errors']==item['compile_errors']==0
            (out/(label+'-scientific-mutations.json')).write_text(json.dumps(receipt,indent=2)+'\n')
            runs[name]={'observed_red':[sorted(item['observed_red']) for item in receipt['results']]}
    results[label]=dict(suites=runs,sources={path:sha256((project/path).read_bytes()).hexdigest() for path in binding['members']})
(out/'measured.json').write_text(json.dumps(dict(results=results,binding=binding),indent=2)+'\n')
