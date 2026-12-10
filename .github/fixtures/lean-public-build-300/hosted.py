"""Run both public FILEMAP entries against the declared and physically retired configurations."""
import hashlib,json,os,platform,shutil,subprocess,tomllib
from pathlib import Path
cfg=json.loads(Path(__file__).with_name('selection.json').read_bytes())
host=Path.cwd();mode=os.environ['SUBJECT']
out=Path(os.environ['RUNNER_TEMP'])/'lean-checker-evidence';out.mkdir()
env=os.environ|dict(MISE_TRUSTED_CONFIG_PATHS=str(host),MISE_CEILING_PATHS=str(host.parent),MISE_ACTIVATE_AGGRESSIVE='1',SCRIBE_DOTNET=shutil.which('dotnet'))
lean=Path('Meta/lean-build-workspace/mise.toml');checker=Path(cfg['checker_profile'])
states={}
def git(*args):return subprocess.check_output(['git',*args])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def record(label,kind='normal'):
    assert not git('status','--porcelain'),(label,git('status','--porcelain'))
    rows={}
    for entry,args in (('direct',['make','filemap-conform']),('registered',['make','ci-unit','UNIT=filemap'])):
        r=subprocess.run(args,env=env,capture_output=True,timeout=2400)
        for stream in ['stdout','stderr']:(out/(label+'-'+entry+'.'+stream)).write_bytes(getattr(r,stream))
        data=r.stdout+b'\n'+r.stderr
        findings=sorted(x.decode() for x in data.splitlines() if x.startswith(b'FILEMAP-'))
        infra=[x.decode() for x in data.splitlines() if x.startswith(b'INFRASTRUCTURE_FAILURE')]
        if kind.startswith('legacy'):
            expected = [b'expected the issued report preparation workspace'] if kind=='legacy-report' else [b'expected the issued public Lean build workspace']
            if mode=='candidate' and not infra:
                assert r.returncode==0 and not findings,(label,entry,r.returncode,data[-1800:])
            else:
                assert r.returncode==2 and infra and not findings and any(v in data for v in expected),(label,entry,r.returncode,data[-1800:])
        elif kind=='wrong-checker' or (kind=='historical-rollback' and infra):
            assert r.returncode==2 and b'expected the issued public Lean build workspace' in data,(label,entry,r.returncode,data[-1800:])
        elif kind=='missing':
            assert r.returncode==2 and infra and b'Carriers.lean' in data,(label,entry,r.returncode,data[-1800:])
        else:
            assert not infra and ((r.returncode==2 and findings) or (r.returncode==0 and not findings)),(label,entry,r.returncode,data[-1800:])
        rows[entry]=dict(exit=r.returncode,findings=findings,errors=infra)
    assert rows['direct']==rows['registered'],(label,rows)
    states[label]=dict(tree=git('rev-parse','HEAD^{tree}').decode().strip(),results=rows)
    if mode=='retired':
        assert not Path('tools').exists() and not Path('Meta/tools-release.json').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
    return rows
def set_pin(path,text):
    if path.read_text()!=text:
        path.write_text(text);git('add','--',path);git('-c','user.name=FILEMAP','-c','user.email=qualification@invalid','commit','-qm','Exercise one issued component pin')
def executable(path,tool):
    runenv=env|dict(MISE_OVERRIDE_CONFIG_FILENAMES='mise.toml',MISE_CEILING_PATHS=str(host/'Meta'))
    return Path(subprocess.check_output(['mise','-q','-C',path.parent,'exec','http:'+tool,'--','/usr/bin/which',tool],env=runenv,text=True).strip())
def verify_checker(key):
    path=executable(checker,'trureturing-ci-check')
    arch={'Linux':'linux-aarch64','Darwin':'macos-aarch64'}[platform.system()]
    assert sha(path)==cfg[key]['files'][arch]['binary_sha256']
def verify_workspace():
    path=executable(lean,'trureturing-compiled-judge-runtime')
    arch={'Linux':'linux-arm64','Darwin':'macos-arm64'}[platform.system()]
    assert sha(path)==cfg['workspace_digests'][arch]['binary']
    return path.parent
source=cfg['retired' if mode=='retired' else 'base']
prepare=Path('Meta/report-prepare-workspace/mise.toml')
assert git('rev-parse','HEAD').decode().strip()==source and checker.read_text()==cfg['selected_profile']
assert lean.read_text()==cfg['workspace300'] and prepare.read_text()==cfg['prepare298']
git('update-ref','refs/remotes/origin/dev',cfg['base'])
if mode=='candidate':
    subprocess.run(['make','install-tools'],env=env,check=True)
    pin=json.loads(Path('Meta/tools-release.json').read_bytes())
    assert sha(Path('build/tools-releases')/(pin['sha256']+'.tar.gz'))==pin['sha256']

verify_checker('installed_checker')
base=verify_workspace()
native=record('declared')
selected=record('selected')
assert selected==native
set_pin(checker,cfg['issued_profile'])
verify_checker('checker')
record('issued-96-on-298','legacy-report')
set_pin(checker,cfg['previous_profile'])
verify_checker('prior_checker')
record('issued-95-on-298','legacy-report')
set_pin(prepare,cfg['prepare186'])
record('previous-on-300','legacy-build')
set_pin(checker,cfg['issued_profile'])
verify_checker('checker')
record('issued-96-on-186')
set_pin(checker,cfg['selected_profile'])
verify_checker('installed_checker')
assert record('compatible-on-186')==states['issued-96-on-186']['results']
set_pin(prepare,cfg['prepare298'])
assert record('restored')==selected
if mode=='retired':
    path='tools/lean-inspector/LeanInformationAudit/ReadoutProvenance/Carriers.lean'
    member=base/path
    backup=base/'held-filemap-registered-source'
    assert member.is_file() and not backup.exists()
    assert sha(member)==cfg['workspace_digests'][{'Linux':'linux-arm64','Darwin':'macos-arm64'}[platform.system()]]['sources'][path]
    member.rename(backup)
    try:record('missing-member','missing')
    finally:backup.rename(member)
    assert record('restored-member')==selected
assert git('rev-parse','HEAD^{tree}').decode().strip()==cfg['trees'][source]
assert record('restored-host')==native
(out/'verified.json').write_text(json.dumps(dict(controller=os.environ['GITHUB_SHA'],mode=mode,system=platform.system(),source=source,states=states),indent=2)+'\n')
