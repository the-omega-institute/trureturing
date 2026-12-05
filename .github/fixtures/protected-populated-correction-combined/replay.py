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
assert rollback.returncode==2 and rows['previous-on-clean']==rows['clean']
assert sha(new.parent/'managed/StrataLint.dll')!=sha(old.parent/'managed/StrataLint.dll')
# Use the ordinary Make report producer so the reader authenticates the original
# report, its materials and its provenance before checking release coverage.
selected = 'D5.S0.Conventions.TotalCode'
empty_roots = set(message.removeprefix(prefix).split(', '))
assert selected in empty_roots and len(empty_roots) == 6617
bundle = out/'scoped-lean-report.json'
report_env = dict(os.environ, LEAN_REPORT=str(bundle), FULL_BUILD='0',
                  LEAN_NUM_THREADS='1', STRATALINT_CACHE_WRITES='false', STRATALINT_ACCEPT_COLD_BUILD='1')
target = 'LEAN_TARGETS='+selected
for entry in ('lean-report-prepare','lean-report-scoped'):
    subprocess.run(['make',entry,target],env=report_env,check=True)
assert bundle.is_file() and bundle.stat().st_size > 0
reports.write_bytes(os.fsencode(bundle)+b'\0')
populated = run('populated',new,args)
assert populated.returncode == 2
populated_message, = rows['populated']['diagnostics']
assert populated_message.startswith(prefix)
remaining = set(populated_message.removeprefix(prefix).split(', '))
assert remaining == empty_roots - {selected}
expected_report = sha(bundle)
original_report = bundle.read_bytes()
bundle.write_bytes(original_report+b' ')
try:
    tampered = run('tampered-content',new,args)
    assert tampered.returncode == 2 and rows['tampered-content']['diagnostics'] != rows['populated']['diagnostics']
finally:
    bundle.write_bytes(original_report)
assert not (root/'tools/.release-sha256').exists() and not list((root/'build/tools-releases').glob('*.tar.gz'))
assert (root/'tools').is_dir()
old_generated=run('rollback-generated',old,args)
assert old_generated.returncode==2 and c['archived_pin']+'.tar.gz' in rows['rollback-generated']['diagnostics'][0]
# Preserve the exact real workspace in place for the authenticated controls.
archive=root/'build/tools-releases'/(c['archived_pin']+'.tar.gz')
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',refs['head']],check=True)
assert sha(archive)==c['archived_pin'] and not (root/'tools/.release-sha256').exists()
run('authenticated',new,args)
assert rows['authenticated']==rows['populated']
run('previous-authenticated',old,args)
assert 'report dependency source reader: missing or unreadable tracked or changed Inspector source' in rows['previous-authenticated']['diagnostics'][0]
archive.rename(out.parent/'original-protected-report-archive.tar.gz')
archive.write_bytes(b'corrupt historical archive')
damaged=run('damaged',new,args)
assert damaged.returncode==2 and 'digest mismatch' in rows['damaged']['diagnostics'][0]
archive.unlink()
assert not git('status','--porcelain') and sha(bundle)==expected_report
(out/'report-control.json').write_text(json.dumps(dict(platform=platform.system(),root=selected,retired=refs['retired'],
 report_sha256=sha(bundle),report_bytes=bundle.stat().st_size,empty_missing=len(empty_roots),populated_missing=len(remaining)),indent=2)+'\n')
