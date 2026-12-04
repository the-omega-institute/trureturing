"""Run the public Scribe and FILEMAP recipes across the retired and original historical checkouts."""
from pathlib import Path
import hashlib
import json
import os
import platform
import re
import subprocess
import zipfile


root = Path.cwd()
out = Path(os.environ['RUNNER_TEMP'])/'managed-build-results'
out.mkdir()
retired = os.environ['HOST_RETIRED']
clean_env = os.environ | {f'MISE_{key}_DIR':str(root.parent/('retirement-mise-'+key.lower())) for key in ('DATA','CACHE','STATE')}
clean_env['MISE_TRUSTED_CONFIG_PATHS'] = str(root)
clean_env['MISE_CEILING_PATHS'] = str(root.parent)
records = dict(platform=platform.system(),retired=retired,rows={})


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def git(*args, cwd=root):
    return subprocess.check_output(['git', *args], cwd=cwd, text=True).strip()


def snapshot(cwd):
    return dict(pin=(cwd/'Meta/tools-release.json').exists(),tools=(cwd/'tools').exists(),
                archives=sorted(p.name for p in (cwd/'build/tools-releases').glob('*.tar.gz')))


def save():
    (out/'results.json').write_text(json.dumps(records,indent=2)+'\n')


def run(label, cwd, env, args):
    stdout, stderr = [out/(label+suffix) for suffix in ('.out','.err')]
    with stdout.open('wb') as data, stderr.open('wb') as errors:
        rc = subprocess.run(args,cwd=cwd,env=env,stdout=data,stderr=errors).returncode
    row = records['rows'][label] = dict(argv=args,exit=rc,after=snapshot(cwd))
    save()
    return row, stdout.read_text(errors='replace')


def exercise(label, cwd, env):
    row, text = run(label+'-release',cwd,env,['make','scribe-release'])
    if row['exit']==0:
        generated = cwd/'Generated/scribe-release'
        summary = re.findall(r'^resources (release|verify-release): entries=(\d+) totalSha256=([a-f0-9]{64})$',text,re.M)
        assert [entry[0] for entry in summary]==['release','verify-release']
        assert summary[0][1:]==summary[1][1:] and int(summary[0][1])>0
        assert 'SCRIBE_RELEASE verified ' in text
        archive = generated/'scribe-resources.zip'
        with zipfile.ZipFile(archive) as z:
            assert z.testzip() is None
        row.update(entries=int(summary[0][1]),manifest_sha256=summary[0][2],
                   artifacts={p.name:{'bytes':p.stat().st_size,'sha256':digest(p)} for p in generated.iterdir() if p.is_file()})
    save()


empty = {'pin':False,'tools':False,'archives':[]}
assert git('rev-parse','HEAD')==retired and snapshot(root)==empty
assert not Path(clean_env['MISE_DATA_DIR']).exists()
assert not git('status','--porcelain')
assert not any(Path(clean_env['MISE_'+name+'_DIR']).exists() for name in ('DATA','CACHE','STATE'))
records['rust'] = subprocess.check_output(['rustup','run','1.95.0','rustc','--version'], text=True).strip()
assert records['rust'].startswith('rustc 1.95.0 ')
exercise('retired',root,clean_env)
row = records['rows']['retired-release']
assert row['exit']==0 and snapshot(root)==empty
assert row['entries']==21498 and row['manifest_sha256']=='9aca0992cf3a9201f1948a5e95eac88d82d2f62a34b1a08770b94deeed3191ad'
