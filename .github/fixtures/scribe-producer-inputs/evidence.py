import hashlib,json,os,subprocess,tarfile
from pathlib import Path
d=Path(__file__).resolve().parent
w=d/'host'
business=json.loads((d/'business.json').read_text())
p=w/business['path'];path=business['path']
reg='Meta/ReportProducers/scribe-content.json'
project_file='tools/StrataLint.Lean/StrataLint.Lean.csproj'
pin='Meta/tools-release.json'
archive=Path(os.environ['PROBE_ARCHIVE'])
env=dict(os.environ,MISE_TRUSTED_CONFIG_PATHS=str(w),MISE_ACTIVATE_AGGRESSIVE='1')
inputs=d/'affected.paths';inputs.write_bytes(path.encode()+b'\0')
def git(*args):return subprocess.check_output(['git',*args],cwd=w,text=True).strip()
def commit(msg):git('commit','-m',msg);return git('rev-parse','HEAD')
def write(obj): (d/'results.json').write_text(json.dumps(obj,indent=2)+'\n')
res=[]
def test(name,expected,fragment=None):
    assert p.read_bytes()==(d/'b.result.json').read_bytes()
    changes=git('diff','--name-only').splitlines()
    assert changes==[path],changes
    result=subprocess.run(['mise','-C','Meta/local-gate','exec','http:trureturing-scribe-lean-inputs','--','/usr/bin/env','-C',str(w),'trureturing-scribe','lean-inputs','--affected','--paths-from',str(inputs),'--base','HEAD'],cwd=w,env=env,capture_output=True)
    (d/(name+'.stdout')).write_bytes(result.stdout);(d/(name+'.stderr')).write_bytes(result.stderr)
    row=dict(name=name,head=git('rev-parse','HEAD'),exit=result.returncode,message=result.stderr.decode().strip().splitlines()[-1:] if result.returncode else [],plan=json.loads(result.stdout) if result.returncode==0 else None)
    res.append(row);write(res);print(row,flush=True)
    assert row['exit']==expected,(name,result)
    if fragment:assert any(fragment in line for line in row['message']),(name,result)
def stage(msg):git('add','--',path);return commit(msg)
def rewind_business():p.write_bytes((d/'a.result.json').read_bytes())
def apply_business():p.write_bytes((d/'b.result.json').read_bytes())
assert git('rev-parse','HEAD')=='ae39546b9c3f212e53017eb53253522f849b1f1b'
assert hashlib.sha256(archive.read_bytes()).hexdigest()==json.loads((w/pin).read_text())['sha256']
rewind_business();before=stage('Replay the actual predecessor of the selected Evidence receipt')
subprocess.run(['python3','.github/scripts/install-tools.py','--archive',archive],cwd=w,env=env,check=True)
strict_ptr=json.loads((w/reg).read_text())
apply_business();test('locked-original',0);rewind_business()
# Establish a real lockless snapshot: no installed files, stamp, archive cache or tracked pin.
(w/'tools').rename(d/'installed-tools');(w/'build/tools-releases').rename(d/'original-cache')
git('rm','--',pin);missing=commit('Reproduce the selected-source workspace after removing the tools lock')
apply_business();test('without-lock-original',2,'references absent input: '+project_file);rewind_business()
with tarfile.open(archive) as t:
    entry=next(x for x in t.getmembers() if x.name.rstrip('/')==project_file)
    raw=t.extractfile(entry).read()
assert raw==(d/'installed-tools'/project_file.removeprefix('tools/')).read_bytes()
real=w/project_file;real.parent.mkdir(parents=True);real.write_bytes(raw)
git('add','-f','--',project_file);candidate=commit('Probe only the genuine registered Lean project from the pinned archive')
apply_business();test('project-only-candidate',2,'required registration has no files after exclusions: Meta/tools-release.json');rewind_business()
(w/reg).write_text(json.dumps(dict(strict_ptr,projects=[project_file,'tools/Unregistered/Missing.csproj']),indent=2)+'\n')
git('add','--',reg);commit('Exercise strict rejection of a second absent project declaration')
apply_business();test('candidate-strict',2,'references absent input: tools/Unregistered/Missing.csproj');rewind_business()
git('restore','--source='+candidate,'--staged','--worktree','--',reg);commit('Restore the original strict producer declaration')
git('rm','--',project_file);commit('Roll back just the registered project restoration')
apply_business();test('without-lock-rollback',2,'references absent input: '+project_file);rewind_business()
assert not (w/pin).exists() and not (w/'build/tools-releases').exists() and not (w/'tools').exists()
git('restore','--source='+before,'--staged','--worktree','--',pin);commit('Restore the sampled tools pin')
(d/'installed-tools').rename(w/'tools');(d/'original-cache').rename(w/'build/tools-releases')
apply_business();test('locked-restored',0);rewind_business()
assert res[0]['plan']==res[-1]['plan'] and res[1]['message']==res[-2]['message']
