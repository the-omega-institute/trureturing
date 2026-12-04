"""Materialize the published compiler/report cache in a separate donor checkout."""
from pathlib import Path
import json,os,shutil,subprocess
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
donor=out.parent/'ordinary-cache-donor'
sha=os.environ['CACHE_DONOR']
def cmd(*args,cwd=root,env=None):
    subprocess.run(args,cwd=cwd,env=env,check=True)
def count(dir):
    return sum(1 for _ in dir.rglob('*.olean'))
assert not (root/'tools').exists() and not (root/'build/tools-releases').exists()
assert not (root/'Meta/tools-release.json').exists() and not count(root/'.lake/build')
cmd('git','init','-q',donor)
cmd('git','remote','add','origin','https://github.com/the-omega-institute/trureturing.git',cwd=donor)
cmd('git','fetch','--depth=1','--no-tags','origin',sha,cwd=donor)
cmd('git','checkout','-q','-B','dev',sha,cwd=donor)
cmd('git','update-ref','refs/remotes/origin/dev',sha,cwd=donor)
env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(donor),'MISE_CEILING_PATHS':str(donor.parent),'STRATALINT_CACHE_REPO':'the-omega-institute/trureturing'}
args=['make','lean-cache-from-github-without-mathlib','LEAN_CACHE_TAG=lean-modules-'+sha]
with (out/'donor-cache.log').open('wb') as log:
    with subprocess.Popen(args,cwd=donor,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            log.write(line)
            print(line.decode(errors='replace').rstrip(),flush=True)
        rc=proc.wait()
build=donor/'.lake/build'
n=count(build)
status=dict(source=sha,command=args,exit=rc,donor_oleans=n,had_aggregate=(donor/'tools/.release-sha256').is_file())
if n and not rc:
    dest=root/'.lake/build'
    if dest.exists():
        assert not any(dest.iterdir()), 'candidate already has project outputs'
        dest.rmdir()
    build.rename(dest)
status['installed_compiler_objects']=count(root/'.lake/build')
(out/'donor.json').write_text(json.dumps(status,indent=2)+'\n')
print('PUBLIC_CACHE_DONOR',json.dumps(status),flush=True)
# The host owns this isolated temporary clone. Only its project cache has crossed.
shutil.rmtree(donor)
assert not (root/'tools').exists() and not (root/'build/tools-releases').exists()
