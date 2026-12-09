"""Build the analysis workflow's Reg target, with and without the installed Tools release."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import tempfile

control = Path(__file__).resolve().parent
root = Path.cwd()
results = Path(os.environ['TRIAL_RESULT'])
results.mkdir(parents=True, exist_ok=True)
selection = json.loads((control/'selection.json').read_bytes())
target = 'regInspector/LeanInformationAuditRegAnalysis'
module = 'LeanInformationAuditRegAnalysis.Projection.ProjectionCounts'
olean = root/'.lake/build/lean-inspector/reg/lib/lean'/(module.replace('.','/')+'.olean')
pin = root/'Meta/tools-release.json'
cache = root/'build/tools-releases'
installed = root/'tools'
script = installed/'lean-inspector/build_inputs.py'
rows = {}

def git(*args):
    return subprocess.check_output(['git',*args],cwd=root)

def run(label, revision, goal='lean', *, collision=False, bad_target=False, retired=False):
    git('checkout','-q','--detach',selection[revision])
    original = pin.read_bytes()
    if retired:
        pin.unlink()
    try:
        olean.unlink(missing_ok=True)
        supplied = 'regInspector/NonexistentAnalysisFixtureTarget' if bad_target else target
        command = ['make',goal,'LEAN_TARGETS='+supplied]
        with (results/(label+'.log')).open('wb') as log:
            code = subprocess.run(command,stdout=log,stderr=subprocess.STDOUT).returncode
        output = (results/(label+'.log')).read_text(errors='replace')
        row = dict(exit=code,revision=selection[revision],command=command)
        if collision:
            reason = 'runtime file collision at '+str(script)
            assert code==2 and reason in output and not olean.exists(),(label,code,output[-3000:])
            row['reason'] = reason
        elif bad_target:
            assert code==2 and supplied.split('/')[-1] in output and 'runtime file collision' not in output,(label,code,output[-3000:])
        else:
            assert code==0 and olean.is_file() and olean.stat().st_size>0,(label,code,str(olean),output[-3000:])
            row.update(module=hashlib.sha256(olean.read_bytes()).hexdigest(),bytes=olean.stat().st_size,path=str(olean.relative_to(root)))
        rows[label] = row
        (results/'results.json').write_text(json.dumps(rows,indent=2)+'\n')
    finally:
        if retired:
            pin.write_bytes(original)

def main():
    start = git('rev-parse','HEAD').decode().strip()
    declared = json.loads(pin.read_bytes())
    assert start==selection['restored']
    stamp = installed/'.release-sha256'
    assert stamp.read_text().strip()==declared['sha256']
    assert (cache/(declared['sha256']+'.tar.gz')).is_file()
    reference = script.read_bytes()
    assert hashlib.sha256(reference).hexdigest()=='2986240c9c3f5341473db968e64466e9602c3cf7844bb970a08e1479e21e6e4a'
    try:
        run('original','base',collision=True)
        run('installed','candidate')
        run('rollback','rollback','build',collision=True)
        run('restored','restored','build')
        try:
            script.write_bytes(reference+b'\n')
            run('changed-installed-bytes','candidate',collision=True)
        finally:
            script.write_bytes(reference)
        run('missing-target','candidate',bad_target=True)
        with tempfile.TemporaryDirectory(dir=results.parent) as tmp:
            parked = Path(tmp)
            installed.rename(parked/'tools')
            cache.rename(parked/'cache')
            try:
                run('original-clean','base')
                run('clean','candidate')
                run('original-retired','base','build',retired=True)
                run('retired','restored','build',retired=True)
                assert not stamp.exists() and not list(cache.glob('*.tar.gz'))
            finally:
                for path,name in [(installed,'tools'),(cache,'cache')]:
                    if path.exists():
                        shutil.rmtree(path)
                    (parked/name).rename(path)
    finally:
        git('checkout','-q','--detach',start)
    assert len({r['module'] for r in rows.values() if r['exit']==0})==1
    assert script.read_bytes()==reference and not git('status','--porcelain')

if __name__=='__main__':
    main()
