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
# Compare the same genuine report with each physical workspace state.
selected = 'D5.S0.Conventions.TotalCode'
empty_roots = set(message.removeprefix(prefix).split(', '))
assert len(empty_roots) == 6617 and selected in empty_roots
bundle = out/'scoped-lean-report.json'
report_env = dict(os.environ, LEAN_REPORT=str(bundle), FULL_BUILD='0', LEAN_NUM_THREADS='1',
                  STRATALINT_CACHE_WRITES='false', STRATALINT_ACCEPT_COLD_BUILD='1')
for entry in ('lean-report-prepare','lean-report-scoped'):
    subprocess.run(['make',entry,'LEAN_TARGETS='+selected],env=report_env,check=True)
expected = sha(bundle)
assert not git('status','--porcelain') and not git('ls-files','--','tools')
tools = root/'tools'
work = out.parent/'generated-workspace'
assert tools.is_dir() and not tools.is_symlink() and not work.exists()
files = sorted(p.relative_to(root).as_posix() for p in tools.rglob('*') if p.is_file())
(out/'generated-paths.txt').write_text('\n'.join(files)+'\n')
details={}
def check(label,populated=True,exe=None):
    assert sha(bundle)==expected
    reports.write_bytes(os.fsencode(bundle)+b'\0' if populated else b'')
    res=run(label,exe or new,args)
    lines=rows[label]['diagnostics']
    missing=set(lines[0].removeprefix(prefix).split(', ')) if len(lines)==1 and lines[0].startswith(prefix) else None
    details[label]=dict(exit=res.returncode,missing=len(missing) if missing is not None else None,
        removed=sorted(empty_roots-missing) if missing is not None else None,
        extra=sorted(missing-empty_roots) if missing is not None else None,
        diagnostic=(lines[0][:260] if lines else None))
    return details[label]
check('generated-empty',False)
check('generated-report')
tools.rename(work)
try:
    check('parked-empty',False)
    check('parked-report')
    tools.mkdir()
    try:
        check('empty-directory-empty',False)
        check('empty-directory-report')
    finally:
        if tools.is_dir() and not any(tools.iterdir()):tools.rmdir()
finally:
    if not tools.exists():work.rename(tools)
assert tools.is_dir() and not work.exists()
archive=root/'build/tools-releases'/(c['archived_pin']+'.tar.gz')
assert not archive.exists() and not (tools/'.release-sha256').exists()
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',refs['head']],check=True)
assert sha(archive)==c['archived_pin']
check('archive-generated-report')
check('archive-generated-previous',exe=old)
tools.rename(work)
try:
    check('archive-parked-report')
finally:
    if not tools.exists():work.rename(tools)
assert not git('status','--porcelain') and sha(bundle)==expected
(out/'observations.json').write_text(json.dumps(dict(platform=platform.system(),bundle_sha256=expected,
    base=refs['head'],retired=refs['retired'],generated_count=len(files),cases=details),indent=2)+'\n')
