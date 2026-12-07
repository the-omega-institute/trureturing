"""Run the protected Node action on a single checked-out immutable host."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'compiler-restore-results'
out.mkdir(exist_ok=True)
cfg=json.loads(os.environ['COMPILER_RESTORE_INPUT'])
mode=os.environ['COMPILER_RESTORE_MODE']
sha=cfg['refs']['retired' if mode=='restored' else mode]
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==sha
historical=mode in ('original','selected','withdrawn')
assert (root/'Meta/tools-release.json').exists()==historical
if historical:
    subprocess.run(['make','install-tools'],check=True)
else:
    assert not (root/'tools/.release-sha256').exists()
    subprocess.run(['make','install-inspector-manifests'],check=True)
file=out/'requested';empty=out/'empty';unknown=out/'unknown'
empty.write_text('')
file.write_text('D5.S0.Conventions.TotalCode\n')
unknown.write_text('D5.NoSuchModuleForCacheReplay\n')
env=os.environ|dict(GITHUB_EVENT_NAME='pull_request',GITHUB_JOB='current',INPUT_OPERATION='restore-compilers',
                    STRATALINT_CACHE_WRITES='false',MISE_ACTIVATE_AGGRESSIVE='1')
workflow=(root/'.github/workflows/ci-current.yml').read_text().split('      - name: Restore published compiler shards and eligible Lake seeds\n',1)[1].split('\n      - ',1)[0]
assert 'uses: ./.github/actions/lean-report-cache' in workflow and 'operation: restore-compilers' in workflow
def records():
    build=root/'.lake/build'
    def digest(p):
        with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
    return {str(p.relative_to(build)):digest(p) for pattern in ('*.olean','*.ilean','*.zip') for p in build.rglob(pattern) if p.is_file()}
def call(case,targets):
    op=subprocess.run(['node','.github/actions/lean-report-cache/run.mjs'],env=env|{'INPUT_TARGETS-FILE':str(targets)},
                      stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=900)
    (out/(case+'.stdout')).write_bytes(op.stdout);(out/(case+'.stderr')).write_bytes(op.stderr)
    stats=[json.loads(line) for line in op.stdout.splitlines() if line.startswith(b'{')]
    return dict(exit=op.returncode,stats=stats[-1] if stats else None)
ok=mode not in ('cold_original','withdrawn','retired_old')
rows={}
for case,targets in [('empty',empty),('missing',out/'absent'),('real',file),('warm',file),('unknown',unknown)]:
    if not ok and case!='empty':continue
    before=records()
    row=call(case,targets)
    after=records()
    row['changed']={path:digest for path,digest in after.items() if before.get(path)!=digest}
    rows[case]=row
    (out/'result.json').write_text(json.dumps(dict(mode=mode,head=sha,rows=rows),indent=2)+'\n')
    assert row['exit']==(0 if ok and case!='missing' else 1),(mode,case,row)
    assert not any(name.endswith('.zip') for name in row['changed']),row
    if ok and case=='empty':assert row['stats']=={'requested':0,'compiler_restored':0}
    if case=='real':
        assert row['stats']['requested']>0 and row['stats'].get('compiler_seeded',0)+row['stats']['compiler_restored']>0,row
        assert any(path.endswith('.olean') for path in row['changed']),row
if not historical:
    assert not (root/'tools/.release-sha256').exists() and not list((root/'build/tools-releases').glob('*.tar.gz'))
