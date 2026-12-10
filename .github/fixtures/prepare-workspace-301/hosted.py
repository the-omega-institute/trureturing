"""Exercise the two registered Make callers with each released profile independently withdrawn."""
from pathlib import Path
import hashlib,json,os,platform,shutil,subprocess,tomllib
folder=Path(__file__).resolve().parent
plan=json.loads((folder/'selection.json').read_bytes())
out=Path(os.environ['RUNNER_TEMP'])/'prepare-workspace-evidence';out.mkdir()
kind=os.environ['SUBJECT'];head=plan[kind]
def git(*args):return subprocess.check_output(['git',*args])
def sha(value):return hashlib.sha256(value).hexdigest()
assert git('rev-parse','HEAD').decode().strip()==head
git('update-ref','refs/remotes/origin/dev',plan['base'])
workspace=Path(plan['workspace']);checker=Path(plan['checker'])
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(Path.cwd()),MISE_CEILING_PATHS=str(Path.cwd().parent),MISE_ACTIVATE_AGGRESSIVE='1',SCRIBE_DOTNET=shutil.which('dotnet'),PYTHONDONTWRITEBYTECODE='1')
old={p:git('show',plan['base']+':'+str(p)) for p in (workspace,checker)}
new={p:p.read_bytes() for p in old}
assert {str(p):sha(value) for p,value in old.items()}==plan['old']
assert {str(p):sha(value) for p,value in new.items()}==plan['new']
if kind=='candidate':
    subprocess.run(['make','install-tools'],env=env,check=True)
    stamp=Path('tools/.release-sha256').read_text().strip()
    assert stamp==plan['aggregate']['sha256']
system,arch=platform.system(),platform.machine()
assert (system,arch) in [('Linux','aarch64'),('Darwin','arm64')]
platform_key='macos-aarch64' if system=='Darwin' else 'linux-aarch64'
def binary(profile,tool):
    data=subprocess.check_output(['mise','-q','-C',profile.parent,'exec','http:'+tool,'--','/usr/bin/which',tool],env=env,text=True).strip()
    return Path(data).resolve()
workspace_binary=binary(workspace,'trureturing-compiled-judge-runtime')
checker_binary=binary(checker,'trureturing-ci-check')
def hash_file(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
assert hash_file(workspace_binary)==plan['runtime']['files'][platform_key]['executable']
assert hash_file(checker_binary)==plan['validator']['files'][platform_key]['binary_sha256']
for name,digest in plan['workspace_members'].items():
    assert hash_file(workspace_binary.parent/name)==digest
entries={'direct':['make','filemap-conform'],'registered':['make','ci-unit','UNIT=filemap']}
rows={}
for label,withdraw in [('selected',None),('previous-checker',checker),('previous-workspace',workspace),('restored',None)]:
    git('checkout','--quiet','--detach',head)
    if withdraw:
        withdraw.write_bytes(old[withdraw]);git('add','--',str(withdraw))
        git('-c','user.name=Qualification','-c','user.email=qualification@invalid','commit','--quiet','-m','Withdraw one report preparation component')
        assert git('diff','--name-only',head,'HEAD').decode().splitlines()==[str(withdraw)]
    row={}
    for caller,argv in entries.items():
        proc=subprocess.run(argv,capture_output=True,env=env,timeout=2360)
        record=dict(argv=argv,exit=proc.returncode)
        for stream in ('stdout','stderr'):
            data=getattr(proc,stream);(out/(label+'-'+caller+'.'+stream)).write_bytes(data);record[stream]=sha(data)
        lines=(proc.stdout+b'\n'+proc.stderr).decode(errors='replace').splitlines()
        findings=[line for line in lines if line.startswith('FILEMAP-')]
        failures=[line for line in lines if line.startswith('INFRASTRUCTURE_FAILURE ')]
        record.update(findings=findings,failures=failures)
        row[caller]=record
        (out/(label+'.json')).write_text(json.dumps(row)+'\n')
        if kind=='retired' and label=='previous-checker':
            assert proc.returncode==2 and not findings and failures==['INFRASTRUCTURE_FAILURE filemap-conform: Meta/report-prepare-workspace/mise.toml: expected the issued report preparation workspace'],record
        else:
            assert not failures and ((proc.returncode==0 and not findings) or (proc.returncode==2 and findings)),record
        if kind=='candidate':assert not findings and proc.returncode==0
    assert row['direct']['findings']==row['registered']['findings'] and row['direct']['exit']==row['registered']['exit']
    if label in ('restored','previous-workspace') or (kind=='candidate' and label=='previous-checker'):
        for key,entry in row.items():assert entry['findings']==rows['selected'][key]['findings'] and entry['exit']==rows['selected'][key]['exit']
    if kind=='retired':assert not Path('tools').exists() and not Path('Meta/tools-release.json').exists()
    assert not git('status','--porcelain').strip()
    rows[label]=row
(out/'verified.json').write_text(json.dumps(dict(head=head,base=plan['base'],controller=os.environ['GITHUB_SHA'],platform=platform_key,kind=kind,rows=rows))+'\n')
