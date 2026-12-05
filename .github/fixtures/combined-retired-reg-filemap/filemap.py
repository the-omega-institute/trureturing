from pathlib import Path
import hashlib
import json
import os
import platform
import subprocess

out = Path(os.environ['RUNNER_TEMP'])/'ledger-entry-results'
out.mkdir(exist_ok=True)
head = os.environ['TEST_HOST_CANDIDATE']
rollback = os.environ['CHECKER_ROLLBACK']
rows = {}
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def observe(name, *args):
    result = subprocess.run(['make',*args],capture_output=True)
    (out/(name+'.out')).write_bytes(result.stdout)
    (out/(name+'.err')).write_bytes(result.stderr)
    data = result.stdout+b'\n'+result.stderr
    findings = [s for s in data.splitlines() if s.startswith(b'FILEMAP-')]
    assert b'INFRASTRUCTURE_FAILURE' not in data, data[-1300:]
    rows[name]=dict(exit=result.returncode,count=len(findings),sha256=hashlib.sha256(b'\n'.join(findings)).hexdigest())
    print(name,rows[name],flush=True)
    return findings
assert git('rev-parse','HEAD')==head and not git('status','--porcelain')
assert git('diff','--name-only',head,rollback)=='Meta/filemap-producer/mise.toml'
for label,sha in [('candidate',head),('rollback',rollback)]:
    git('switch','--quiet','--detach',sha)
    assert not Path('Meta/tools-release.json').exists() and not Path('tools').exists()
    a=observe(label,'filemap-conform')
    b=observe(label+'-registered','ci-unit','UNIT=filemap')
    assert a and a==b and rows[label]['exit']==rows[label+'-registered']['exit']==2
    assert not Path('tools').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
assert rows['candidate']['count'] < rows['rollback']['count']
git('switch','--quiet','--detach',head)
plan=subprocess.run(['make','gate-plan','BASE=HEAD^'],capture_output=True,check=True)
(out/'gate-plan.out').write_bytes(plan.stdout)
assert not Path('tools/.release-sha256').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
(out/'result.json').write_text(json.dumps(dict(head=head,rollback=rollback,platform=platform.system(),rows=rows),indent=2)+'\n')
