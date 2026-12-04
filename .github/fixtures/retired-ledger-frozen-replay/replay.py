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
assert entry == 'frozen-refresh'
folder=Path('Golden/Frozen/state')
relative=Path('D5/S3/ConceptDynamics/InformationEscapeHierarchy/StructuralArena.lean.json')
record=folder/relative
seed=record.read_bytes()
assert hashlib.sha256(seed).hexdigest()=='91f166bccfbbf032378777fc194bbc7f0c4553caae0c485d0730099e40ed7152'
assert len(seed.splitlines())==1 and seed.endswith(b'\n')
original=json.loads(seed)
assert len(original['declarations'])==76
folder.rename(out.parent/'original-frozen-state')
record.parent.mkdir(parents=True)
record.write_bytes(seed)
env=os.environ|dict(SCRIBE_DOTNET=shutil.which('dotnet'),LAKE_ARTIFACT_CACHE='false',LAKE_RESTORE_ARTIFACTS='false')
args=['make','frozen-refresh']
with (out/'make.log').open('wb') as log:
    with subprocess.Popen(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as proc:
        for line in proc.stdout:
            log.write(line)
            print(line.decode(errors='replace').rstrip(),flush=True)
        rc=proc.wait()
log=(out/'make.log').read_text()
result=dict(head=git('rev-parse','HEAD'),entry=entry,command=args,exit=rc,clean=clean(),seed=hashlib.sha256(seed).hexdigest(),state=sha(record))
save(out/'result.json',result)
print('PUBLIC_MAKE',json.dumps(result),flush=True)
assert not any(v['installer'] for v in records.values()) and result['clean']
assert rc==0 and 'FROZEN_REFRESH_OK selectors=1' in log
assert result['state']=='546f265cd128706b75ab3f508439e8ccb6e5640b09a8a9d4d157a1446cc61670'
assert re.search(r'SCOPED_LEAN_REPORT path=.+ sha256=0ae06a59f71a60cc05c14fdcc57da98b7d000ade6d92801919928711b8bc4543',log)
assert json.loads(record.read_bytes())['statement_id']==original['statement_id']
refreshed=json.loads(record.read_bytes())['declarations']
assert all('libraries' in item and 'axioms' in item for item in refreshed)
assert [{k:v for k,v in item.items() if k not in ('libraries','axioms','strict_omega')} for item in refreshed]==original['declarations']
