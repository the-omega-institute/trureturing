"""Run the production bootstrap commands in a fresh checkout of each selected revision."""
import hashlib,json,os,subprocess,sys,textwrap
from pathlib import Path
work=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'bootstrap-results'
out.mkdir(exist_ok=True)
mode=os.environ['BOOTSTRAP_MODE'];cfg=json.loads(os.environ['BOOTSTRAP_INPUT'])
w=(work/'.github/workflows/ci-current.yml').read_text()
assert subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()==cfg[{'historical':'head','retired':'retired','withdrawn':'withdrawn','restored':'restored'}[mode]]
def file(name):return out/name
def write(name,value):file(name).write_text(json.dumps(value,indent=2)+'\n')
def commands(lane):
    body=w.split('  '+lane+':\n',1)[1].split('\n  '+('current' if lane=='source' else 'filemap')+':\n',1)[0]
    return {s.splitlines()[0].removeprefix('id: ').removeprefix('name: '):s for s in body.split('      - ')[1:]}
steps={j:commands(j) for j in ('source','current')}
def script(lane,name):
    text=steps[lane][name].split('        run: ',1)[1]
    if text.startswith('|\n'):return textwrap.dedent(text[2:]).rstrip()
    return text.splitlines()[0]
rows={}
env=os.environ|dict(MISE_ACTIVATE_AGGRESSIVE='1',GITHUB_WORKSPACE=str(work),CI_CHANGED_PATHS_FILE=str(file('changed')),STRATALINT_CI_COMPUTE_BUDGET=str(file('budget')),GITHUB_OUTPUT=str(file('outputs')),CI_BASE=cfg['protected_base'])
def run(key,cmd,expected=None):
    p=subprocess.run(['bash','-euo','pipefail','-c',cmd],cwd=work,capture_output=True,env=env)
    file(key+'.out').write_bytes(p.stdout);file(key+'.err').write_bytes(p.stderr)
    rows[key]=p.returncode
    if expected is not None:assert p.returncode in expected,(key,p.returncode,p.stderr[-5000:],p.stdout[-2000:])
    return p
pin=work/'Meta/tools-release.json';archive=work/'build/tools-releases'
assert pin.is_file()==(mode=='historical') and not (work/'tools').exists()
guard="hashFiles('Meta/tools-release.json') != ''"
for lane in ('source','current'):
    for key in ('Install the pinned tools release','Cache the tools used by the protected base snapshot','nuget','Restore the NuGet packages read-only','judge'):
        assert (guard in steps[lane][key])==(mode!='withdrawn')
for key in ('current_prepare','build_judge'):assert (guard in steps['current'][key])==(mode!='withdrawn')
file('changed').write_bytes(b'Meta/tools-release.json\0')
env['BASE']=cfg['protected_base']
for lane in ('source','current'):
    if pin.is_file() or guard not in steps[lane]['Install the pinned tools release']:
        run(lane+'-install',script(lane,'Install the pinned tools release'),{1} if mode=='withdrawn' else {0})
if mode=='historical':
    run('protected-cache',script('source','Cache the tools used by the protected base snapshot'),{0})
    expected=json.loads(pin.read_bytes())['sha256'];saved=archive/(expected+'.tar.gz')
    assert hashlib.sha256(saved.read_bytes()).hexdigest()==expected
else:assert not (work/'tools').exists() and not list(archive.glob('*.tar.gz'))
if mode!='withdrawn':
    init='mise -C Meta/local-gate exec http:chrono-ci -- chrono-ci budget-seconds restore "$STRATALINT_CI_COMPUTE_BUDGET" 7200 7200.0'
    run('start-budget',init,{0})
    if mode=='historical':
        run('prepare',script('current','current_prepare'),{0});run('judge',script('current','build_judge'),{0})
    run('source',script('source','prefix'),{0})
    assert 'source_status=accepted' in file('outputs').read_text(),file('outputs').read_text()
    file('changed').write_bytes(b'README.md\0')
    run('theory',script('current','Theory-only file and capacity checks'),{0})
    assert b'not-applicable' in file('theory.out').read_bytes()
    docs=['Blueprint/D5/S3/Analytic/Fourier/PositiveDefiniteImaginaryAxis.scribe.cs','Blueprint/D5/S3/Analytic/PowerSeries/DottieInverseSeries.scribe.cs','Blueprint/D5/S3/Analytic/PowerSeries/ScalarComposition.scribe.cs']
    file('changed').write_bytes(b''.join(p.encode()+b'\0' for p in docs))
    run('plan',script('current','lean_plan'),{0})
    plan=json.loads((Path(env['RUNNER_TEMP'])/'current-lean-plan.json').read_bytes())
    assert len(plan['targets'])>0 and sorted(plan['paths'])==sorted(docs)
    rows['targets']=plan['targets'];rows['documents']=plan['paths']
    if mode!='historical':assert not (work/'tools').exists() and not list(archive.glob('*.tar.gz'))
write('results.json',dict(head=cfg['head'],mode=mode,revision=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),rows=rows))
