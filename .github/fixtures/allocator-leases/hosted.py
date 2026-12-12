"""Exercise the host pin with the issued Tools archives and its actual Worktree selection."""
from pathlib import Path
import hashlib
import json
import os
import runpy
import subprocess
import sys
import tempfile

area=Path(__file__).resolve().parent
plan=json.loads((area/'binding.json').read_bytes())
host,out=map(lambda x:Path(x).resolve(),sys.argv[1:])
assert subprocess.check_output(['git','-C',host,'rev-parse','HEAD'],text=True).strip()==plan['head']
assert json.loads((host/'Meta/tools-release.json').read_bytes())==plan['pin']
profile='Meta/worktree-allocator/initialization'
profiles={rel:(host/rel).read_text() for rel in (profile+'/mise.toml',profile+'/source/mise.toml')}
policy=(host/'.chrono-harness/worktree.json').read_bytes()
os.umask(0o022)
with tempfile.TemporaryDirectory(dir=out.parent) as scratch:
    root=Path(scratch).resolve()
    packages=[]
    for role in ('previous','pin'):
        package=root/(role+'.tar.gz')
        with package.open('wb') as handle:
            subprocess.run(['gh','api','--allow-escape-sequences','-H','Accept: application/octet-stream',
                            'repos/the-omega-institute/trureturing-tools/releases/assets/'+str(plan['assets'][role])],stdout=handle,check=True)
        assert hashlib.sha256(package.read_bytes()).hexdigest()==plan[role]['sha256']
        packages.append(package)
    results={}
    for name in ('initialize','claim','allocator'):
        work=root/name
        work.mkdir()
        if name=='initialize':
            results[name]=runpy.run_path(str(area/'probe-provider.py'))['verify'](work,*packages,policy,profiles)
        elif name=='claim':
            receipt=work/'claim.json'
            subprocess.run([sys.executable,area/'probe-claim.py',work,host,*packages,receipt],check=True)
            results[name]=json.loads(receipt.read_bytes())
        else:
            results[name]=runpy.run_path(str(area/'fresh-provider.py'))['verify'](
                work,host,packages[1],profiles,policy,plan['pin'],host/'.github/scripts/install-tools.py')
    out.write_text(json.dumps(dict(head=plan['head'],pins=[plan[k]['sha256'] for k in ('previous','pin')],
                                   worktree=plan['worktree'],observations=results),indent=2)+'\n')
