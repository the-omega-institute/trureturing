"""Run the same program-only change through the public Make test on each fixed host ref."""
import hashlib
import json
import os
import platform
import re
import subprocess
import tomllib
from pathlib import Path

out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
revs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback_lean','rollback_ci')}
target='D5Checks.CompareLocalDecls'
source=Path('src/D5Checks/CompareLocalDecls.lean')
product=Path('.lake/build/lib/lean/D5Checks/CompareLocalDecls.olean')
rows={}
def git(*args): return subprocess.check_output(['git',*args],text=True).strip()
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def checkout(key):
    git('switch','--quiet','--detach',revs[key])
    assert git('rev-parse','HEAD')==revs[key] and not git('status','--porcelain')
def save():
    (out/'results.json').write_text(json.dumps(dict(platform=platform.system(),refs=revs,rows=rows),indent=2)+'\n')
def park(key):
    for path in [Path('tools'),Path('build/tools-releases')]:
        if path.exists():
            dest=Path(os.environ['RUNNER_TEMP'])/(key+'-'+path.name)
            assert not dest.exists()
            path.rename(dest)
def run(label, change):
    original=source.read_bytes()
    assert original==subprocess.check_output(['git','show','HEAD:'+source.as_posix()])
    source.write_bytes(original+change)
    product.unlink(missing_ok=True)
    try:
        with (out/(label+'.stdout')).open('wb') as stdout,(out/(label+'.stderr')).open('wb') as stderr:
            code=subprocess.run(['make','test','BASE=HEAD'],stdout=stdout,stderr=stderr).returncode
    finally:
        source.write_bytes(original)
    output=(out/(label+'.stdout')).read_bytes()
    scope=re.search(rb'CI_PR_LEAN report_targets=(\d+) program_targets=(\d+)',output)
    rows[label]=dict(exit=code,scope=[int(v) for v in scope.groups()] if scope else None,
        olean=digest(product) if product.exists() else None,
        stamp=Path('tools/.release-sha256').exists(),archives=sorted(p.name for p in Path('build/tools-releases').glob('*.tar.gz')))
    print(label,rows[label],flush=True)
    save()
    return rows[label]
caller='Meta/local-gate/mise.toml'
if git('diff','--name-only',revs['retired'],revs['rollback_lean'])==caller:
    def profile(ref):return tomllib.loads(git('show',ref+':'+caller))['tools']
    actual=profile(revs['retired'])
    for rev,tool in [('rollback_lean','http:trureturing-compiled-judge-runtime'),('rollback_ci','http:trureturing-ci-check')]:
        back=profile(revs[rev])
        assert set(back)==set(actual) and [k for k in actual if actual[k]!=back[k]]==[tool]
    assert not git('diff','--name-only',revs['base'],revs['head'],'--','Meta/scoped-report-workspace','Meta/filemap-producer','Meta/current-admission','Golden')
else:
    assert git('diff','--name-only',revs['retired'],revs['rollback_lean'])=='Meta/scoped-report-workspace/mise.toml'
assert git('diff','--name-only',revs['retired'],revs['rollback_ci'])=='Meta/local-gate/mise.toml'
positive=b'\n-- Rebuild the actual host program.\n'
negative=b'\n#check MissingProgramWorkspaceReplayDeclaration\n'
for key in ('retired','rollback_lean','rollback_ci','base','head'):
    checkout(key)
    if key in ('base','head'):
        subprocess.run(['make','install-tools'],check=True)
        pin=json.loads(Path('Meta/tools-release.json').read_bytes())
        assert digest(Path('build/tools-releases')/(pin['sha256']+'.tar.gz'))==pin['sha256']
    elif Path('Meta/tools-release.json').exists() or Path('tools/.release-sha256').exists():
        raise ValueError('retired tree began with the aggregate')
    row=run(key,positive)
    if key in ('retired','base','head'):
        run(key+'-invalid',negative)
    park(key)
assert all(row['scope']==[0,1] for row in rows.values()), rows
for k in ('retired','head','base'):
    assert rows[k]['exit']==0 and rows[k+'-invalid']['exit']==2, rows
    assert rows[k]['olean'] and rows[k]['olean']==rows['base']['olean'], rows
    assert any(b'MissingProgramWorkspaceReplayDeclaration' in (out/(k+'-invalid.'+f)).read_bytes() for f in ('stderr','stdout')), k
for k in ('retired','retired-invalid','rollback_ci','rollback_lean'):
    assert not rows[k]['stamp'] and not rows[k]['archives'], rows[k]
for k,marker in [('rollback_ci',b'lean-cache-run.sh: No such file'),('rollback_lean',b'Usage: trureturing-compiled-judge-runtime')]:
    assert rows[k]['exit']==2 and not rows[k]['olean'] and marker in (out/(k+'.stderr')).read_bytes(), k
