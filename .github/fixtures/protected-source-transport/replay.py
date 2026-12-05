"""Exercise each actual command from the first protected source transport group."""
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tomllib

host = Path.cwd()
out = Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
head = subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
assert head == os.environ['RETIRED_HOST']
assert not (host/'tools').exists() and not (host/'Meta/tools-release.json').exists()
source = (host/'.github/workflows/ci-current.yml').read_text().split('\n  source:\n',1)[1]
step = source.split('      - name: Verify the changed generation transport\n        shell: bash\n        run: |\n',1)[1]
first = step.split('          fi\n',1)[0].splitlines()
assert first[0].startswith('          if grep -zEq') and all(line.startswith('            ') for line in first[1:])
commands = [shlex.split(line) for line in first[1:]]
assert len(commands) == 13 and all(command[:2] in (['python3','-B'],['node','--test']) for command in commands)
assert all((host/args[-1]).is_file() for args in commands)
profile = host/'Meta/lean-cache-ensure/mise.toml'
tool = 'http:trureturing-compiled-judge-runtime'
pin = tomllib.loads(profile.read_text())['tools'][tool]['version']
assert pin.endswith('.pr.164')
env = os.environ.copy()
env.pop('PYTHONPATH',None)
binary = subprocess.check_output(['mise','-q','-C',profile.parent,'exec',tool,'--','mise','which',tool.removeprefix('http:'),'--tool',tool],
                                 env={**env,'MISE_CONFIG_FILE':str(profile)},text=True).strip()
support = Path(binary).resolve(strict=True).parent/'tools/scripts/worktree'
assert support.is_dir() and not support.is_relative_to(host)
rows={}
for mode,child_env in [('retired',env),('released-support',env|{'PYTHONPATH':str(support)})]:
    for cmd in commands:
        name=mode+'-'+Path(cmd[-1]).stem
        proc=subprocess.run(cmd,env=child_env,capture_output=True,timeout=1800)
        (out/(name+'.stdout')).write_bytes(proc.stdout)
        (out/(name+'.stderr')).write_bytes(proc.stderr)
        rows[name]=dict(argv=cmd,exit=proc.returncode,stdout_sha256=hashlib.sha256(proc.stdout).hexdigest(),stderr_sha256=hashlib.sha256(proc.stderr).hexdigest())
        (out/'inventory.json').write_text(json.dumps(dict(head=head,pin=pin,rows=rows),indent=2)+'\n')
        print(name,proc.returncode,flush=True)
assert not (host/'tools').exists() and not list((host/'build/tools-releases').glob('*.tar.gz'))
assert rows['retired-test-check-staged-compiler']['exit']!=0
assert all(rows[x]['exit']==0 for x in ('retired-test-generation','retired-test','retired-test-read-module-reports','retired-test-compiler-release-coordinator'))
