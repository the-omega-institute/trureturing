from pathlib import Path
import hashlib
import json
import subprocess
import sys
import tarfile
from probe import verify

fixture=Path(__file__).resolve().parent
plan=json.loads((fixture/'binding.json').read_bytes())
host=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()==plan['head']
inputs=out.parent/'host-inputs'
for name in ('Makefile','Meta/worktree-run/mise.toml','Meta/worktree-notify/mise.toml','Meta/worktree-explicit/source/mise.toml','Meta/worktree-explicit-linux-arm64/mise.toml','Meta/worktree-explicit/mise.toml','.chrono-harness/worktree.json','Meta/tools-release.json','.github/scripts/install-tools.py'):
    target=inputs/name
    target.parent.mkdir(exist_ok=True,parents=True)
    target.write_bytes((host/name).read_bytes())
assert json.loads((inputs/'Meta/tools-release.json').read_bytes())==plan['pin']
packages=[]
for role in ('previous','pin'):
    pin=plan[role]
    path=out.parent/(role+'.tar.gz')
    with path.open('wb') as body:
        subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream','repos/the-omega-institute/trureturing-tools/releases/assets/'+str(plan['assets'][role])],stdout=body,check=True)
    assert hashlib.sha256(path.read_bytes()).hexdigest()==pin['sha256']
    packages.append((pin,path))
selected=out.parent/'selected.sh'
with tarfile.open(packages[1][1]) as arc:
    selected.write_bytes(arc.extractfile('tools/scripts/worktree-init.sh').read())
verify(inputs,packages[0][1],selected,out,packages,plan.get('retained'))
original=json.loads(out.read_bytes())
out.write_text(json.dumps(dict(head=plan['head'],pins=[p['sha256'] for p,_ in packages],observations=original),indent=2)+'\n')
