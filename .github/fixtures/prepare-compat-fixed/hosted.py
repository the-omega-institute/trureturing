"""Run the scoped prepare entry from a clean hosted checkout."""
from pathlib import Path
import hashlib, json, os, platform, subprocess, tempfile, tomllib
root=Path.cwd()
temp=Path(os.environ['RUNNER_TEMP'])
out=temp/'prepare-evidence'
out.mkdir()
fixture=Path(__file__).parent
cfg=json.loads((fixture/'input.json').read_bytes())
profile=Path('Meta/report-prepare-workspace/mise.toml')
pin=Path('Meta/tools-release.json')
inventory=Path('tools/scripts/worktree/lean_artifact_inventory.py')
module="D5.S3.ConceptDynamics.InformationEscapeHierarchy.StructuralArena"
binary='trureturing-compiled-judge-runtime'
target=Path('.lake/build/lib/lean')/Path(module.replace('.','/')+'.olean')
env=os.environ|dict(MISE_ACTIVATE_AGGRESSIVE="1",MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root.parent),STRATALINT_CACHE_WRITES="false",STRATALINT_ACCEPT_COLD_BUILD="1",PYTHONDONTWRITEBYTECODE="1",DOTNET_CLI_USE_MSBUILD_SERVER="0",MSBUILDDISABLENODEREUSE="1",UseSharedCompilation="false",LAKE_ARTIFACT_CACHE="false",LAKE_RESTORE_ARTIFACTS="false")
def digest(data):return hashlib.sha256(data).hexdigest()
def read(path):return digest(path.read_bytes())
def call(*cmd):return subprocess.check_output(cmd,env=env,text=True).strip()
head=call("git","rev-parse","HEAD")
assert head==cfg['head'] and not Path('tools').exists()
assert not Path('.git/trureturing-solution-source').exists()
assert pin.read_text()==cfg['lock']
selected=profile.read_bytes()
previous=cfg['previous'].encode()
assert digest(selected)==cfg['profile'] and selected!=previous
log=out/'install.log'
with log.open('wb') as stream:
    subprocess.run(['make','install-tools'],env=env,stdout=stream,stderr=subprocess.STDOUT,check=True)
archive=Path('build/tools-releases')/(json.loads(cfg['lock'])['sha256']+'.tar.gz')
assert read(archive)==json.loads(cfg['lock'])['sha256']
assert read(inventory)=='0497154dab41657f56f43e509ee2469b3af05f27351beb70d10f2eea8cff5f5f'
assert inventory.stat().st_mode&0o777==0o644
assert (root/inventory).resolve()==root/inventory
original=inventory.read_bytes()
rows={}
def measure(label,contents,refused=False):
    profile.write_bytes(contents)
    args=['lean-report-prepare','LEAN_TARGETS='+module]
    plan=call('make','-n',*args)
    assert 'Meta/report-prepare-workspace' in plan and 'SCOPED_PREPARE_ROOTS' in plan
    before=read(inventory)
    log=out/(label+'.log')
    with log.open('wb') as stream:
        status=subprocess.run(['make',*args],env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
    assert read(inventory)==before and pin.read_text()==cfg['lock']
    transcript=log.read_text(errors='replace')
    path=Path(call('mise','-C',str(profile.parent),'which',binary,'--tool','http:'+binary))
    row=dict(profile=digest(contents),binary=read(path),inventory=before,status=status)
    if refused:
        assert status==2 and 'runtime file collision at '+str(root/inventory) in transcript,(label,status,transcript[-1100:])
    else:
        assert status==0 and target.is_file(),(label,status,transcript[-1100:])
        row['object']=read(target)
    rows[label]=row
    print(label,row,flush=True)
try:
    measure('previous',previous,True)
    measure('candidate',selected)
    inventory.write_bytes(original+b'\n# invalid input\n')
    measure('altered',selected,True)
    inventory.write_bytes(original)
    measure('withdrawn',previous,True)
    measure('restored',selected)
finally:
    inventory.write_bytes(original)
    profile.write_bytes(selected)
assert rows['candidate']==rows['restored'] and rows['previous']==rows['withdrawn']
assert rows['candidate']['binary']!=rows['previous']['binary']
assert not call("git","diff","--name-only")
(out/'accepted.json').write_text(json.dumps(dict(head=head,runner=platform.system(),rows=rows),indent=2))
