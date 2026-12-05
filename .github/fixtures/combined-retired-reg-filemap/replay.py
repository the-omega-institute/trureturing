from pathlib import Path
import hashlib,json,os,re,shutil,subprocess,sys
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'ledger-entry-results'
out.mkdir(exist_ok=True)
entry=os.environ['PUBLIC_ENTRY']
assert entry in ('deposit','deposit-uncovered','frozen-refresh','test')
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest() if p.is_file() else None
def save(p,data):p.write_text(json.dumps(data,indent=2)+'\n')
def clean():
    return not Path('Meta/tools-release.json').exists() and not Path('tools/.release-sha256').exists() and not list(Path('build/tools-releases').glob('*.tar.gz'))
assert git('rev-parse','HEAD')==os.environ['TEST_HOST_CANDIDATE'] and clean() and not Path('tools').exists()
assert git('diff','--name-status','HEAD^','HEAD')=='D\tMeta/tools-release.json'
targets=re.search(r'^TOOLS_TARGETS\s*:=\s*(.+)$',Path('Makefile').read_text(),re.M).group(1).split()
records={}
for goal in targets:
    p=subprocess.run(['make','-n',goal],capture_output=True)
    records[goal]=dict(exit=p.returncode,installer=any(x.strip()==b'python3 -I -B .github/scripts/install-tools.py' for x in p.stdout.splitlines()))
save(out/'plans.json',dict(head=git('rev-parse','HEAD'),targets=records))
print('DEFAULT_PLANS',len(records),[k for k,v in records.items() if v['installer']],flush=True)
assert all(v['exit']==0 for v in records.values())
protected='f6bfe8bd3a1a66efd17684ffa8f58ab7d137c5c3'
base='D5/S3/Analytic/Chebyshev/PositivityThreshold'
record=Path('Golden/Frozen/state/'+base+'.lean.json')
mirror=Path('Blueprint/'+base+'.md')
report=Path('.lake/build/stratalint/delivery-lean-report.json')
args=['make',entry]
initial_md=sha(mirror)
if entry.startswith('deposit'):
    assert git('rev-parse',protected+'^{commit}')==protected
    record.unlink(missing_ok=True)
    args+=['BASE='+protected,'GID='+base+'.forall_pos_eval_T_iff_one_le']
elif entry=='frozen-refresh':
    folder=Path('Golden/Frozen/state')
    rel=Path('D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean.json')
    historical=json.loads((folder/rel).read_bytes())
    folder.rename(out.parent/'original-frozen-state')
    record=folder/rel
    record.parent.mkdir(parents=True)
    seed=historical|dict(declarations=[{k:v for k,v in item.items() if k not in ('libraries','axioms','strict_omega')} for item in historical['declarations']])
    assert len(seed['declarations'])==76
    record.write_text(json.dumps(seed,ensure_ascii=False,indent=2)+'\n')
else:
    lean=Path('D5/S3/Arith/Additive/HooshmandQuestion332.lean')
    with lean.open('a') as stream:stream.write('\n')
    args.append('BASE=HEAD')
env=os.environ|dict(SCRIBE_DOTNET=shutil.which('dotnet'),LAKE_ARTIFACT_CACHE='false',LAKE_RESTORE_ARTIFACTS='false')
with (out/'make.log').open('wb') as log:
    with subprocess.Popen(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            log.write(line);print(line.decode(errors='replace').rstrip(),flush=True)
        rc=proc.wait()
data=dict(head=git('rev-parse','HEAD'),entry=entry,command=args,exit=rc,clean=clean(),state=sha(record),report=sha(report),mirror=sha(mirror))
save(out/'result.json',data);print('PUBLIC_MAKE',json.dumps(data),flush=True)
assert clean()
if rc:sys.exit(rc)
if entry.startswith('deposit'):
    assert data['state']=='a5ed2e92ad57f0ef162fcdee68b5cc74a3da9f1ed5086716e132712c1b8885e5' and data['mirror']==initial_md
    assert data['report']=='2a47876bdbc7cdba30229ca502bf3ab203ef46031cffbfbb8e3eb9c6df9c22fb'
elif entry=='frozen-refresh':
    assert data['state']=='546f265cd128706b75ab3f508439e8ccb6e5640b09a8a9d4d157a1446cc61670'
