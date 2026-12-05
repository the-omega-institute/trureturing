"""Run the same public default from two clean checkouts retaining the tools lock."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess

cfg=json.loads(os.environ['HISTORY_REFS'])
directory=Path(os.environ['RUNNER_TEMP'])
out=directory/'test-scope-replay'
out.mkdir(exist_ok=True)
git=lambda *args:subprocess.check_output(['git',*args],text=True).strip()
origin=git('rev-parse','refs/remotes/origin/dev')
results={'origin':origin,'rows':{}}
for name,commit in [('candidate',cfg['head']),('previous',cfg['base'])]:
    host=directory/('clean-default-'+name)
    subprocess.run(['git','worktree','add','--quiet','--detach',host,commit],check=True)
    assert not (host/'tools').exists() and (host/'Meta/tools-release.json').is_file()
    assert git('-C',host,'rev-parse','origin/dev')==origin
    env=os.environ|{'MISE_TRUSTED_CONFIG_PATHS':str(host),'MISE_CEILING_PATHS':str(host.parent),'SCRIBE_DOTNET':shutil.which('dotnet')}
    for key in ('BASE','CHECK_BASE','TRURETURING_ADMISSION','TRURETURING_SCRIBE_PROJECTION'):
        env.pop(key,None)
    for key in ('LAKE_CACHE_DIR',):
        env[key]=str(host/'.lake/ci-artifact-cache')
    argv=['make','test']
    print(name,commit,origin,argv,flush=True)
    with (out/(name+'.out')).open('wb') as stdout,(out/(name+'.err')).open('wb') as stderr:
        cp=subprocess.run(argv,env=env,cwd=host,stdout=stdout,stderr=stderr)
    output=(out/(name+'.out')).read_text(errors='replace').splitlines()
    errors=(out/(name+'.err')).read_text(errors='replace').splitlines()
    assert not git('-C',host,'diff','HEAD','--name-only')
    targets=[line for line in output if line.startswith('CI_PR_LEAN ')]
    lock=json.loads((host/'Meta/tools-release.json').read_bytes())
    archive=host/'build/tools-releases'/(lock['sha256']+'.tar.gz')
    if archive.is_file():
        with archive.open('rb') as data:assert hashlib.file_digest(data,'sha256').hexdigest()==lock['sha256']
    results['rows'][name]={'argv':argv,'revision':commit,'status':cp.returncode,'targets':targets,'tools':(host/'tools').is_dir(),'archive':archive.is_file(),'tail':(output+errors)[-12:]}
    (out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    assert not any(line.startswith('CI_TEST_HISTORY ') for line in output)
    print(name,cp.returncode,targets,flush=True)
