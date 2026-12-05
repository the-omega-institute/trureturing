"""Measure the ordinary Make entry on the registered program workspace from a clean host."""
from pathlib import Path
import hashlib
import json
import os
import platform
import signal
import subprocess
import time

root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def store():
    path=out/'result.json'
    temp=path.with_suffix('.part')
    temp.write_text(json.dumps(result,indent=2)+'\n')
    temp.replace(path)
revision=git('rev-parse','HEAD')
origin=git('rev-parse','refs/remotes/origin/dev')
assert revision==os.environ['TEST_HOST_CANDIDATE']
assert git('remote','get-url','origin').rstrip('/').removesuffix('.git').endswith('the-omega-institute/trureturing')
assert git('status','--porcelain')==''
assert not any(Path(path).exists() for path in ('Meta/tools-release.json','tools','.lake','build/tools-releases'))
profiles=['Makefile','Meta/local-test-history/mise.toml','Meta/current-admission/mise.toml','Meta/ci-unit-definition/mise.toml','Meta/local-gate/mise.toml','Meta/ci-checks.json']
keys=('BASE','CHECK_BASE','STRATALINT_ACCEPT_COLD_BUILD','FULL_BUILD','LEAN_NUM_THREADS','LAKE_CACHE_DIR','LAKE_ARTIFACT_CACHE','LAKE_RESTORE_ARTIFACTS','STRATALINT_CACHE_WRITES')
assert all(k not in os.environ for k in keys)
assert len(json.loads(Path('Meta/ci-checks.json').read_bytes())['published_materials'])==6
result=dict(argv=['make','test'],revision=revision,origin=origin,platform=platform.system(),arch=platform.machine(),environment={k:os.environ.get(k) for k in keys},origin_pin=json.loads(git('show',origin+':Meta/tools-release.json')),initial_clean=True,profiles={p:git('rev-parse',revision+':'+p) for p in profiles},markers=[],exit=None,timed_out=False)
store()
started=time.monotonic()
with (out/'make.log').open('wb') as log:
    child=subprocess.Popen(result['argv'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
    def expire(*_):
        result['timed_out']=True
        store()
        os.killpg(child.pid,signal.SIGTERM)
    signal.signal(signal.SIGALRM,expire)
    signal.alarm(330*60)
    for line in child.stdout:
        log.write(line)
        log.flush()
        text=line.decode(errors='replace').rstrip()
        if text.startswith(('CI_','LEAN_CACHE ','COLD_BUILD_REFUSED','INFRASTRUCTURE_FAILURE','error:','make: ***')):
            result['markers'].append(text[:1200])
            print(text[:500],flush=True)
            store()
    result['exit']=child.wait()
    signal.alarm(0)
result.update(elapsed_seconds=round(time.monotonic()-started,2),tools=Path('tools').exists(),stamp=Path('tools/.release-sha256').exists(),git_status=git('status','--porcelain'),program_objects=len(list(Path('.lake/build/lean-inspector').glob('*/lib/lean/**/*.olean'))))
result['archives']={}
for archive in Path('build/tools-releases').glob('*.tar.gz'):
    with archive.open('rb') as stream:result['archives'][archive.name]=hashlib.file_digest(stream,'sha256').hexdigest()
store()
assert not result['tools'] and not result['stamp'] and not Path('Meta/tools-release.json').exists()
assert not git('diff','HEAD','--name-only') and result['origin']==git('rev-parse','origin/dev')
