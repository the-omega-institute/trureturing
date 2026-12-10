"""Compare both host entries before and after selecting the issued checker."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys

os.environ.update(MISE_TRUSTED_CONFIG_PATHS=str(Path.cwd()), MISE_CEILING_PATHS=str(Path.cwd().parent),
                  MISE_ACTIVATE_AGGRESSIVE='1', SCRIBE_DOTNET=shutil.which('dotnet'), PYTHONDONTWRITEBYTECODE='1')
control=Path(__file__).parent
config=json.loads((control/'subjects.json').read_text())
lane=os.environ['SUBJECT']
subject=config[lane]
out=Path(os.environ['RUNNER_TEMP'])/'partition-filemap-evidence'
out.mkdir()
member='tools/scripts/worktree/lean-cache-input.sh'
profile=Path('Meta/filemap-producer/mise.toml')
commands={'direct':['make','filemap-conform'], 'registered':['make','ci-unit','UNIT=filemap']}
target='FILEMAP-PATTERN-EMPTY '+member+': non-run-local FILEMAP pattern matches no tracked repository path'
sha=lambda b:hashlib.sha256(b).hexdigest()
def git(*args):
    return subprocess.check_output(['git',*args],text=True).strip()
def save(name,v): (out/(name+'.json')).write_text(json.dumps(v,indent=2)+'\n')
def pin(name,expected):
    profile.write_bytes((control/(name+'.toml')).read_bytes())
    assert sha(profile.read_bytes())==expected
    git('add','--',str(profile))
    git('-c','user.name=FILEMAP qualification','-c','user.email=qualification@invalid','commit','-qm','Measure the checker selected by the host')
    assert not git('status','--porcelain')
def run(label,ops=commands,infra=False):
    result={}
    for kind,argv in ops.items():
        x=subprocess.run(argv,capture_output=True,timeout=3000)
        streams={}
        for k in ('stdout','stderr'):
            raw=getattr(x,k); (out/(label+'-'+kind+'.'+k)).write_bytes(raw);streams[k]=sha(raw)
        lines=(x.stdout+b'\n'+x.stderr).decode(errors='replace').splitlines()
        report=[l for l in lines if l.startswith('FILEMAP-')]
        errors=[l for l in lines if 'TRURETURING_FILEMAP_COMPILED_JUDGE_RUNTIME:' in l]
        result[kind]=dict(argv=argv,exit=x.returncode,findings=report,provider_errors=errors,**streams)
        save(label,result)
        if infra:
            assert x.returncode!=0 and errors and any(member in line or 'tools/scripts/worktree/lean_cache.py' in line for line in errors), (label, x.stderr[-1600:], x.stdout[-900:])
        else:
            assert len(report)==len(set(report)) and not errors
            assert (x.returncode,len(report)>0) in ((0,False),(2,True)), (label,x.stderr[-1600:],x.stdout[-900:])
    if len(ops)==2: assert result['direct']['findings']==result['registered']['findings']
    return result
def findings(result): return {k:v['findings'] for k,v in result.items()}
assert git('rev-parse','HEAD','HEAD^{tree}').splitlines()==[subject['head'],subject['tree']]
assert not git('status','--porcelain')
assert sha(profile.read_bytes())==subject['old']
git('update-ref','refs/remotes/origin/dev','HEAD^')
aggregate=Path('Meta/tools-release.json').is_file()
assert aggregate == (lane=='ordinary-live')
if aggregate:
    install=subprocess.run(['make','install-tools'],capture_output=True,timeout=3000)
    (out/'install.stdout').write_bytes(install.stdout);(out/'install.stderr').write_bytes(install.stderr)
    assert install.returncode==0,install.stderr[-1500:]
before=run('original')
if not aggregate:
    assert target in before['direct']['findings']
    assert not Path(member).exists()
pin(lane+'-new',subject['new'])
selected=run('selected')
if aggregate:
    assert findings(selected)==findings(before)
else:
    assert all([l for l in previous if l!=target]==selected[key]['findings'] for key,previous in findings(before).items())
    runtime=Path(subprocess.check_output(['mise','which','trureturing-compiled-judge-runtime','--tool','http:trureturing-compiled-judge-runtime'],text=True).strip()).resolve(strict=True)
    source=runtime.parent/member
    expected='04c0587304c61849c8e7d5ca7e94fb3928018d1ff009d7ca9aa22165d998225f'
    measured=sha(source.read_bytes())
    assert measured==expected and stat.S_IMODE(source.stat().st_mode)==0o755
    save('installed',dict(runtime=sha(runtime.read_bytes()),member=member,sha256=measured,mode='0755'))
    if lane=='fixed':
        # Only mutate this job's private runner install. Make chooses the runtime by its real root pin.
        backup=out/'held-original'
        source.rename(backup)
        try:
            run('withdrawn',{'direct':commands['direct']},infra=True)
        finally: backup.rename(source)
        original=source.read_bytes()
        try:
            source.write_bytes(original+b'\n')
            corrupt=run('changed',{'direct':commands['direct']},infra=True)
            assert any('SHA-256' in e for e in corrupt['direct']['provider_errors'])
        finally: source.write_bytes(original)
        try:
            source.chmod(0o644)
            bad_mode=run('plain',{'direct':commands['direct']},infra=True)
            assert any('published mode' in e for e in bad_mode['direct']['provider_errors'])
        finally: source.chmod(0o755)
        assert sha(source.read_bytes())==expected
        helper = runtime.parent/'tools/scripts/worktree/lean_cache.py'
        assert sha(helper.read_bytes()) == 'f6b1c5a77b8ed75c7348c90051302677c676b0c326c39aeacbb4d8a9c2b1a5ac'
        held = out/'held-helper'
        helper.rename(held)
        try:
            rejected = run('withdrawn-helper', {'direct': commands['direct']}, infra=True)
            assert any('lean_cache.py' in e for e in rejected['direct']['provider_errors'])
        finally:
            held.rename(helper)
        # A real staged deletion must not be filled by the provider.
        issued_head=git('rev-parse','HEAD')
        local=Path(member);local.parent.mkdir(parents=True,exist_ok=True)
        shutil.copy2(source,local)
        git('add','-f','--',member)
        git('-c','user.name=FILEMAP qualification','-c','user.email=qualification@invalid','commit','-qm','Temporarily track the host-owned startup script')
        git('rm','-q','--',member)
        assert git('diff','--cached','--name-status').splitlines()==['D\t'+member]
        deleted=run('staged-deletion',{'direct':commands['direct']})
        assert target in deleted['direct']['findings']
        git('checkout','--detach','--force',issued_head)
        assert not Path(member).exists()
pin(lane+'-old',subject['old'])
rollback=run('rollback')
assert findings(rollback)==findings(before)
pin(lane+'-new',subject['new'])
restored=run('restored')
assert findings(restored)==findings(selected)
assert not git('status','--porcelain')
save('finished',dict(subject=subject,platform=sys.platform,aggregate=aggregate,before=len(before['direct']['findings']),after=len(selected['direct']['findings'])))
print(lane,len(before['direct']['findings']),len(selected['direct']['findings']),flush=True)
