"""Compare the installed protected delta readers at the real public gate's report boundary."""
from pathlib import Path
import hashlib,json,os,platform,subprocess
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
c=json.loads(os.environ['HISTORY_CANDIDATE'])
refs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback')}
assert all(refs[k]==c[k] for k in refs)
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def switch(key):
    git('switch','--quiet','--detach',refs[key])
    assert not git('status','--porcelain')
def tool(profile,name,exe=None):
    command=['mise','-q','-C',profile,'exec','http:'+name,'--','sh','-c','command -v "$1"','sh',exe or name]
    path=Path(subprocess.check_output(command,text=True).strip())
    assert path.is_file()
    return path
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
rows={}
def run(label,exe,args):
    obs=subprocess.run([exe,*args],capture_output=True)
    (out/(label+'.out')).write_bytes(obs.stdout)
    (out/(label+'.err')).write_bytes(obs.stderr)
    diags=[s for s in obs.stderr.decode().splitlines() if s.startswith('INFRASTRUCTURE_FAILURE')]
    rows[label]=dict(exit=obs.returncode,stdout=hashlib.sha256(obs.stdout).hexdigest(),diagnostics=diags)
    (out/'results.json').write_text(json.dumps(dict(refs=refs,platform=platform.system(),rows=rows),indent=2)+'\n')
    print(label,obs.returncode,[(s[:125],len(s)) for s in diags],flush=True)
    return obs
os.environ.update(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root.parent),DOTNET_EnableDiagnostics='0')
switch('rollback')
old=tool('Meta/current-admission','trureturing-admission')
switch('retired')
new=tool('Meta/current-admission','trureturing-admission')
native=c['native']['macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64']
assert sha(new)==native['executable_sha256'] and sha(old)==native['previous_executable_sha256']
assert git('diff','--name-status',refs['head'],refs['retired'])=='D\tMeta/tools-release.json'
for p,h in c['protected_sha256'].items():assert sha(root/p)==h
assert not (root/'tools').exists() and not (root/'build/tools-releases').exists()
changed=out/'changed.nul'
changed.write_bytes(subprocess.check_output(['git','diff','--name-only','-z',refs['head'],refs['retired']]))
assert changed.read_bytes()==b'Meta/tools-release.json\0'
reports=out/'reports.nul';reports.write_bytes(b'')
os.environ['TRURETURING_DELTA_SCRIBE_PROJECTION']=str(tool('Meta/local-gate','trureturing-scribe-lean-inputs','trureturing-scribe'))
os.environ['TRURETURING_SCRIBE_CONTENT']=str(tool('Meta/scribe-content','trureturing-scribe-content','trureturing-scribe'))
os.environ['TRURETURING_ADMISSION_REPORT_WORKSPACE']=str(tool('Meta/scoped-report-workspace','trureturing-compiled-judge-runtime'))
projects=tool('.','trureturing-compiled-judge-runtime').parent/'engineering-project-files.txt'
assert projects.is_file()
os.environ['TRURETURING_ENGINEERING_PROJECT_FILES']=str(projects)
args=['check-delta','--protected-base',refs['head'],'--changed-paths-from',changed,'--scoped-reports-from',reports]
first=run('clean',new,args)
assert first.returncode==2
message,=rows['clean']['diagnostics']
prefix='INFRASTRUCTURE_FAILURE scoped Lean report is missing roots: '
assert message.startswith(prefix) and len(set(message[len(prefix):].split(', ')))>0
assert not (root/'tools').exists() and not (root/'build/tools-releases').exists()
rollback=run('previous-on-clean',old,args)
assert rollback.returncode==2 and c['archived_pin']+'.tar.gz' in rows['previous-on-clean']['diagnostics'][0]
switch('head')
subprocess.run(['make','install-tools'],check=True)
archive=root/'build/tools-releases'/(c['archived_pin']+'.tar.gz')
assert sha(archive)==c['archived_pin']
(root/'tools').rename(out.parent/'historical-tools')
switch('retired')
for label,exe in [('authenticated',new),('previous-authenticated',old)]:
    run(label,exe,args)
    assert rows[label]==rows['clean']
archive.rename(out/'original.tar.gz')
archive.write_bytes(b'corrupt historical archive')
damaged=run('damaged',new,args)
assert damaged.returncode==2 and 'digest mismatch' in rows['damaged']['diagnostics'][0]
archive.unlink()
assert not (root/'tools').exists() and not git('status','--porcelain')
