"""Run the unmodified deposit chain against a private local origin and inspect the pushed commit."""
from pathlib import Path
import hashlib,json,os,re,subprocess
root=Path.cwd();fixture=Path(os.environ['LAND_FIXTURE']);scratch=Path(os.environ['RUNNER_TEMP']);out=scratch/'writer-result';out.mkdir()
host=os.environ['AMEND_HOST'];stem='D5/S3/Analytic/Chebyshev/PositivityThreshold';state=Path('Golden/Frozen/state/'+stem+'.lean.json')
source=Path('Blueprint/'+stem+'.scribe.cs');mirror=Path('Blueprint/'+stem+'.md');lean=Path(stem+'.lean')
def process(*args,**options):return subprocess.check_output(list(map(str,args)),**options)
def git(*args):return process('git',*args).decode().strip()
def sha(v):return hashlib.sha256(v).hexdigest()
assert git('rev-parse','HEAD')==host
process('python3','.github/scripts/install-tools.py','--archive-only')
entry=Path('tools/scripts/agent/openproblem/op-land.sh');guard=entry.with_name('op-require-base.sh')
assert entry.read_bytes()==(fixture/'old.sh').read_bytes() and guard.read_bytes()==(fixture/'op-require-base.sh').read_bytes()
oldsrc=source.read_bytes();oldmirror=mirror.read_bytes();oldlean=lean.read_bytes()
old=b'The question treated here is for which s';new=b'The question addressed here is for which s';assert oldsrc.count(old)==oldmirror.count(old)==1
git('config','user.name','Research landing replay');git('config','user.email','research-replay@localhost')
bare=scratch/'research-origin.git';process('git','clone','--bare','--shared',root,bare)
git('remote','set-url','origin',bare);process('git','-C',bare,'update-ref','refs/heads/dev',host)
assert Path(git('remote','get-url','--push','origin')).resolve()==bare.resolve()
paths=out/'scope.paths';paths.write_bytes(str(source).encode()+b'\0')
env=os.environ|{'PATHS':str(paths),'BASE':host,'OP_BASE_GIT':git('rev-parse','--absolute-git-dir'),'DOTNET_CLI_UI_LANGUAGE':'en-US','VSLANG':'1033'}
# Supply the Reg tools from the protected host's installed declaration to the unchanged
# landing script, which resets PATH before the CLR measures a compiled declaration.
config=root/'.config/mise/conf.d'
reg_env=os.environ|{'MISE_OVERRIDE_CONFIG_FILENAMES':'reg-interface.toml','MISE_CEILING_PATHS':str(config.parent)}
for name,key in [('trureturing-reg-manifest','TRURETURING_REG_MANIFEST'),('trureturing-interface-inventory','TRURETURING_INTERFACE_INVENTORY')]:
    binary=process('mise','-q','-C',config,'which',name,'--tool','http:trureturing-interface-inventory',env=reg_env).decode().strip()
    assert Path(binary).is_absolute() and os.access(binary,os.X_OK);env[key]=binary
env['TRURETURING_REG_CONFIG_DIR']=str(config)
trailer=out/'trailer.txt';trailer.write_text('Research-Input: Chebyshev positivity threshold\n')
cases={}
git('switch','-c','research-writer-refusals',host)
Path('Makefile').write_bytes((fixture/'selected.Makefile').read_bytes())
profile=Path('Meta/research-deposit-ledger/mise.toml');profile.parent.mkdir(exist_ok=True,parents=True);profile.write_bytes((fixture/'writer.toml').read_bytes())
state.unlink();git('add','-A');git('commit','-qm','Select the issued research first-freeze writer')
# Produce the precise scoped input through the supported host paths on this checkout before retiring its aggregate.
targets='LEAN_TARGETS='+stem.replace('/','.')
for target in ('lean-report-prepare','lean-report-scoped'):
    cp=subprocess.run(['make',target,targets],env=env,capture_output=True)
    (out/(target+'.stdout')).write_bytes(cp.stdout);(out/(target+'.stderr')).write_bytes(cp.stderr)
    assert cp.returncode==0,(target,cp.stdout[-800:],cp.stderr[-800:])
for name in ('TRURETURING_REG_MANIFEST','TRURETURING_INTERFACE_INVENTORY','TRURETURING_REG_CONFIG_DIR'):
    env.pop(name,None)
# Preserve the protected report and build inputs, withdraw all three aggregate surfaces before the add.
for rel in ('Meta/tools-release.json','tools','build/tools-releases'):
    source_path=Path(rel)
    if source_path.exists():source_path.rename(scratch/('retired-'+source_path.name))
assert not any(Path(rel).exists() for rel in ('Meta/tools-release.json','tools','build/tools-releases'))
valid='.lake/build/stratalint/scoped-lean-report.json'
assert Path(valid).is_file()
retired=subprocess.run(['make','--no-print-directory','research-ledger-add','RESEARCH_MODULE='+stem+'.lean','RESEARCH_REPORT='+valid],env=env,capture_output=True)
(out/'retired-first-freeze.stdout').write_bytes(retired.stdout);(out/'retired-first-freeze.stderr').write_bytes(retired.stderr)
assert retired.returncode==0 and sha(state.read_bytes())=='a5ed2e92ad57f0ef162fcdee68b5cc74a3da9f1ed5086716e132712c1b8885e5',(retired.returncode,retired.stdout[-900:],retired.stderr[-900:])
cases['retired-first-freeze']=dict(exit=0,state=sha(state.read_bytes()))
state.unlink()
def refusal(label):
    args=['make','--no-print-directory','research-ledger-add','RESEARCH_MODULE='+stem+'.lean','RESEARCH_REPORT='+str(out/'missing report.json')]
    proc=subprocess.run(args,env=env,capture_output=True)
    (out/(label+'.stdout')).write_bytes(proc.stdout);(out/(label+'.stderr')).write_bytes(proc.stderr)
    assert proc.returncode!=0 and not state.exists()
    cases[label]=dict(exit=proc.returncode,stdout=proc.stdout.decode(),stderr=proc.stderr.decode())
    return proc
bad=refusal('missing-report');assert b'LEDGER_ALIGN_FAILED' in bad.stderr
profile.write_bytes((fixture/'previous-writer.toml').read_bytes())
rollback=refusal('provider-rollback');assert b'usage: trureturing-lean-deposit deposit|deposit-uncovered' in rollback.stderr
profile.write_bytes((fixture/'writer.toml').read_bytes())
restored=refusal('restored-missing-report');assert b'LEDGER_ALIGN_FAILED' in restored.stderr
(out/'verified.json').write_text(json.dumps(cases,indent=2)+'\n')
