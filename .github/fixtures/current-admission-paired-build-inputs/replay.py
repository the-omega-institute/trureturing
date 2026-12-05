"""Build the same managed admission project on the reviewed source and the paired tools sources."""
from pathlib import Path
import hashlib
import json
import os
import platform
import shutil
import subprocess

w=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'admission-source-results'
out.mkdir()
package=Path(os.environ['RUNNER_TEMP'])/'managed-publish'
baseline=os.environ['MANAGED_SHA']
spec=json.loads(os.environ['SOURCE_INPUTS'])
project='tools/StrataLint.Cli/StrataLint.Cli.csproj'
def git(*args,**kw):return subprocess.check_output(['git',*args],**kw).decode().strip()
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def run(label,argv):
    with (out/(label+'.log')).open('wb') as stream:
        subprocess.run(argv,stdout=stream,stderr=subprocess.STDOUT,check=True)
def save(p,v):
    (out/p).write_text(json.dumps(v,indent=2)+'\n')
assert git('rev-parse','HEAD')==baseline
git('fetch','--no-tags','origin',spec['parent'],*spec['revisions'].values())
patch=subprocess.check_output(['git','diff','--binary',spec['parent'],baseline])
def build(label,ref,changed=False):
    git('switch','--quiet','--detach',ref)
    assert not git('status','--porcelain')
    if ref!=baseline:
        subprocess.run(['git','apply','--index','--3way','-'],input=patch,check=True)
        assert git('diff','--cached','--name-only').splitlines()==spec['overlay']
    if changed:
        witness=w/'tools/StrataLint.Cli/Runtime/ScribeEmissionVerifier.cs'
        with witness.open('a') as f:f.write('\n// Build provenance control.\n')
    # All compilations use one pristine checkout path and a new output directory.
    if package.exists():shutil.rmtree(package)
    run(label,['dotnet','publish',project,'-c','Release','--self-contained','false','-p:UseAppHost=false',
               '-p:RestoreLockedMode=true',f'-p:PathMap={w}=/trureturing-tools','--output',str(package)])
    files={p.relative_to(package).as_posix():digest(p) for p in sorted(package.rglob('*')) if p.is_file()}
    assert {'StrataLint.dll','StrataLint.pdb','StrataLint.Scribe.dll','StrataLint.Engine.dll','StrataLint.deps.json'}<=files.keys()
    save(label+'.json',files)
    git('reset','--hard','--quiet',ref)
    git('clean','-fdqx')
    return files
original=build('issued-source',baseline)
rows={}
for name,ref in spec['revisions'].items():
    before=build(name,ref)
    mismatch=sorted(path for path in original.keys()|before.keys() if original.get(path)!=before.get(path))
    rows[name]=dict(source=ref,count=len(before),differences=mismatch)
    save('partial.json',rows)
    assert not mismatch,(name,mismatch)
control=build('edited-document',baseline,changed=True)
different=sorted(path for path in original.keys()|control.keys() if original.get(path)!=control.get(path))
assert 'StrataLint.pdb' in different,different
save('results.json',dict(platform=platform.system(),sdk=subprocess.check_output(['dotnet','--version'],text=True).strip(),
                          original=baseline,original_count=len(original),rows=rows,control_differences=different))
