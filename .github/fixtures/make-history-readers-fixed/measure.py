"""Run one plain Make default on an independently clean fixed host."""
from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import time

out=Path(os.environ['RUNNER_TEMP'])/'fixed-prefetch-result'
out.mkdir()
refs=json.loads(os.environ['HISTORY_STRICT_REFS'])
case=os.environ['HISTORY_STRICT_CASE']
def git(*a):return subprocess.check_output(['git',*a],text=True).strip()
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def save():
    p=out/'result.part';p.write_text(json.dumps(row,indent=2)+'\n');p.replace(out/'result.json')
keys=('BASE','CHECK_BASE','FULL_BUILD','STRATALINT_ACCEPT_COLD_BUILD','LEAN_NUM_THREADS','LAKE_ARTIFACT_CACHE','LAKE_RESTORE_ARTIFACTS','LAKE_CACHE_DIR','STRATALINT_CACHE_WRITES')
assert not any(key in os.environ for key in keys)
assert git('rev-parse','HEAD')==refs[case] and git('rev-parse','origin/dev')==refs['origin'] and git('status','--porcelain')==''
assert not any(Path(s).exists() for s in ('tools','Meta/tools-release.json','.lake','build/tools-releases'))
pin=json.loads(git('show',refs['origin']+':Meta/tools-release.json'))
row={'case':case,'revision':refs[case],'base':refs['origin'],'pin':pin,'argv':['make','test'],'env':{key:os.environ.get(key) for key in keys},'platform':os.uname().sysname,'arch':os.uname().machine,'markers':[],'downstream':[],'timed_out':False,'exit':None}
save()

manifest = json.loads(Path('lake-manifest.json').read_bytes())
mathlib, = [pkg for pkg in manifest['packages'] if pkg['name'] == 'mathlib']
assert mathlib['rev'] == '56a005855ea17e0b0958f73ec801ae140b0a1679'
subprocess.run(['lake', 'exe', 'cache', 'get', 'Mathlib'], check=True)
mathlib_dir = Path('.lake/packages/mathlib')
assert git('-C', str(mathlib_dir), 'rev-parse', 'HEAD') == mathlib['rev']
assert (mathlib_dir / '.lake/build/lib/lean/Mathlib/Init.olean').is_file()
assert not any(Path(s).exists() for s in ('tools', 'Meta/tools-release.json', 'build/tools-releases'))
assert not list(Path('.lake/build').rglob('*.olean'))
assert not git('diff', '--name-only', 'HEAD')
row['mathlib_cache'] = {'source': mathlib['rev'], 'command': ['lake','exe','cache','get','Mathlib']}
save()

started=time.monotonic()
with (out/'make.log').open('wb') as log:
    child=subprocess.Popen(row['argv'],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
    def stop(*_):
        row['timed_out']=True
        save()
        os.killpg(child.pid,signal.SIGTERM)
        signal.signal(signal.SIGALRM,lambda *_:os.killpg(child.pid,signal.SIGKILL))
        signal.alarm(45)
    signal.signal(signal.SIGALRM,stop)
    signal.alarm(315*60)
    for line in child.stdout:
        log.write(line);log.flush()
        value=line.decode(errors='replace').rstrip()
        if value.startswith('CI_TEST_HISTORY '):row['markers'].append(value.removeprefix('CI_TEST_HISTORY '))
        elif value.startswith(('CI_PR_LEAN ','CI_LEAN ','CI_PLAN ','CI_CURRENT ','CI_READ_LEAN_PLAN ')):row['downstream'].append(value)
        if value.startswith(('CI_','COLD_BUILD_REFUSED','INFRASTRUCTURE_FAILURE','LEAN_CACHE ','make: ***','error:')):
            print(value[:1150],flush=True);save()
    row['exit']=child.wait();signal.alarm(0)
archive=Path('build/tools-releases')/(pin['sha256']+'.tar.gz')
row.update(seconds=round(time.monotonic()-started,2),after=sha(archive) if archive.is_file() else None,log_sha256=sha(out/'make.log'),tools=Path('tools').exists(),stamp=Path('tools/.release-sha256').read_text().strip() if Path('tools/.release-sha256').exists() else None)
save()
assert not row['timed_out'] and not git('diff','--name-only','HEAD')
