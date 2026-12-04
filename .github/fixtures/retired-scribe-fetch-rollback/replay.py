"""Exercise the published resource reader before, during, and after one pin rollback."""
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import zipfile


def git(*args):
    return subprocess.check_output(['git', *args], text=True).strip()


work = Path.cwd()
temp = Path(os.environ['RUNNER_TEMP'])
out = temp/'managed-build-results'
out.mkdir()
retired = os.environ['HOST_RETIRED']
rollback = os.environ['HOST_ROLLBACK']
profile = 'Meta/scribe-fetch/mise.toml'
wanted = '42cf1fc17d0d276956bb9507e36e706351e84af4ca3aa04b181cac84873c2ed9'
expected_zip = '368af4cbf7b89196ea78b510711f40a289fd0066ec6f67f79c14338845714861'
pack = work/'Generated/scribe-resources'/wanted/'scribe-resources.zip'
assert git('rev-parse','HEAD') == retired
assert git('rev-parse',rollback+'^') == retired
assert git('diff','--name-only',retired,rollback) == profile
assert not git('status','--porcelain')
report = dict(platform=platform.system(), retired=retired, rollback=rollback,
              digest=wanted, expected_zip=expected_zip, cases={})


def run(label, argument, env):
    stdout = out/(label+'.stdout')
    stderr = out/(label+'.stderr')
    cmd = ['make','scribe-release-fetch','DIGEST='+argument]
    with stdout.open('wb') as log, stderr.open('wb') as errors:
        result = subprocess.run(cmd,env=env,stdout=log,stderr=errors)
    row = dict(command=cmd, exit=result.returncode, head=git('rev-parse','HEAD'),
               profile_blob=git('rev-parse','HEAD:'+profile),
               tools=(work/'tools').exists(), lock=(work/'Meta/tools-release.json').exists(),
               aggregate_archives=[p.name for p in (work/'build/tools-releases').glob('*.tar.gz')])
    if pack.exists():
        row['zip_sha256'] = hashlib.sha256(pack.read_bytes()).hexdigest()
        row['zip_bytes'] = pack.stat().st_size
    report['cases'][label] = row
    def save():
        (out/'results.json').write_text(json.dumps(report,indent=2)+'\n')
    save()
    assert not row['tools'] and not row['lock'] and not row['aggregate_archives']
    if argument == wanted:
        assert result.returncode == 0 and row.get('zip_sha256') == expected_zip, label
        with zipfile.ZipFile(pack) as z:
            assert z.testzip() is None
            row['zip_members'] = len(z.infolist())
        matches = re.findall(r'resources verify: entries=(\d+) totalSha256=([a-f0-9]{64})',stdout.read_text())
        assert any(int(count)>0 and digest==wanted for count,digest in matches), label
        assert 'SCRIBE_RELEASE fetched ' in stdout.read_text()
        row['entries'] = [int(count) for count,digest in matches if digest==wanted][0]
    else:
        assert result.returncode != 0 and row.get('zip_sha256')==expected_zip, label
    save()


for phase,commit in [('current',retired),('previous',rollback),('restored',retired)]:
    git('switch','--quiet','--detach',commit)
    if pack.exists():
        pack.unlink()
    env = os.environ.copy()
    isolated = temp/('isolated-scribe-fetch-'+phase)
    for name in ['DATA','STATE','CACHE']:
        env['MISE_'+name+'_DIR'] = str(isolated/name.lower())
    env['MISE_CEILING_PATHS']=str(work.parent)
    env['MISE_TRUSTED_CONFIG_PATHS']=str(work)
    run(phase+'-cold',wanted,env)
    run(phase+'-warm',wanted,env)
    run(phase+'-invalid','invalid',env)
assert not git('diff','--name-only') and git('rev-parse','HEAD')==retired
