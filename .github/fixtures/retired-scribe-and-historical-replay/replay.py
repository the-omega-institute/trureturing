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
historical = os.environ['HOST_BASE']
history_tree = Path(os.environ['RUNNER_TEMP'])/'pre-migration'
clean_env = os.environ | {f'MISE_{key}_DIR':str(root.parent/('retirement-mise-'+key.lower())) for key in ('DATA','CACHE','STATE')}
clean_env['MISE_TRUSTED_CONFIG_PATHS'] = str(root)
clean_env['MISE_CEILING_PATHS'] = str(root.parent)
records = dict(platform=platform.system(),retired=retired,base=historical,rows={})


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
    row, text = run(label+'-filemap',cwd,env,['make','filemap'])
    file = cwd/'Generated/FILEMAP.md'
    if row['exit']==0:
        assert file.is_file() and file.stat().st_size>0
        row['rendered'] = {'sha256':digest(file),'bytes':file.stat().st_size}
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
exercise('retired',root,clean_env)
assert snapshot(root)==empty
git('worktree','add','--detach',history_tree,historical)
assert git('rev-parse','HEAD',cwd=history_tree)==historical and not git('status','--porcelain',cwd=history_tree)
old_pin=json.loads((history_tree/'Meta/tools-release.json').read_bytes())
assert old_pin['source_sha']=='95fed2938c463a4e2fceb9215cf940c1f0a25017'
assert snapshot(history_tree)=={'pin':True,'tools':False,'archives':[]}
exercise('historical',history_tree,os.environ)
historical_archive=history_tree/'build/tools-releases'/(old_pin['sha256']+'.tar.gz')
assert digest(historical_archive)==old_pin['sha256']
assert (history_tree/'tools/.release-sha256').read_text().strip()==old_pin['sha256']
records['historical_pin']=old_pin
row,_=run('cache-historical-on-retired',root,clean_env,['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',historical])
assert row['exit']==0 and row['after']=={'pin':False,'tools':False,'archives':[historical_archive.name]}
assert digest(root/'build/tools-releases'/historical_archive.name)==old_pin['sha256']
save()
