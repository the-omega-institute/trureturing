"""Exercise exact historical inputs, the independent components and the real scoped gate."""
from pathlib import Path
import hashlib,json,os,platform,shutil,subprocess
root=Path.cwd();out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay';out.mkdir(exist_ok=True)
c=json.loads(os.environ['HISTORY_CANDIDATE']);fields=('base','head','pure','row','both','other','third')
refs={k:os.environ['HOST_'+k.upper()] for k in fields}
assert all(refs[k]==c[k] for k in refs)
rows={}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def git(*args):return subprocess.check_output(['git',*args],text=True).strip()
def switch(name):
    git('switch','--quiet','--detach',refs[name]);assert not git('status','--porcelain')
def tool(profile,name,exe=None):
    file=Path(subprocess.check_output(['mise','-q','-C',profile,'exec','http:'+name,'--','sh','-ec','command -v "$1"','sh',exe or name],text=True).strip())
    assert file.is_file()
    return file
def admission_diagnostics(data):
    diagnostics=[]
    for line in data.splitlines(keepends=True):
        if line.startswith(b'{"event":"gate_stage_timing"'):
            item=json.loads(line)
            fields={'event','level','scope','stage','status','elapsed_seconds'}
            if (set(item)==fields and item['event']=='gate_stage_timing' and item['scope']=='admission-check'
                    and item['level']=='information' and item['status'] in ('passed','failed')
                    and isinstance(item['stage'],str) and type(item['elapsed_seconds']) in (int,float)):
                # AdmissionCheckTiming writes these phase samples above its one-second threshold.
                continue
        diagnostics.append(line)
    return b''.join(diagnostics)
def compare(label,exe,base='head',command='check-delta'):
    changed=out/'paths.nul'
    changed.write_bytes(subprocess.check_output(['git','diff','--name-only','--no-renames','-z',refs[base],'HEAD']))
    args=['check-source','--current','--protected-base',refs[base]] if command=='check-source' else [command,'--protected-base',refs[base],'--changed-paths-from',changed,'--scoped-reports-from',reports]
    p=subprocess.run([exe,*args],capture_output=True)
    (out/(label+'.out')).write_bytes(p.stdout);(out/(label+'.err')).write_bytes(p.stderr)
    verdict=admission_diagnostics(p.stderr)
    rows[label]=dict(code=p.returncode,stdout=hashlib.sha256(p.stdout).hexdigest(),stderr=hashlib.sha256(p.stderr).hexdigest(),diagnostics=hashlib.sha256(verdict).hexdigest())
    (out/'results.json').write_text(json.dumps(dict(refs=refs,platform=platform.system(),rows=rows),indent=2)+'\n')
    return p.returncode,p.stdout,verdict
os.environ.update(MISE_TRUSTED_CONFIG_PATHS=str(root),MISE_CEILING_PATHS=str(root.parent),DOTNET_EnableDiagnostics='0')
switch('base');old=tool('Meta/current-admission','trureturing-admission')
switch('head');new=tool('Meta/current-admission','trureturing-admission')
plat='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
proof=c['native'][plat]
assert sha(old)==proof['previous_executable_sha256'] and sha(new)==proof['executable_sha256']
assert sha(old.parent/'managed/StrataLint.dll')==proof['previous_gateway_sha256'] and sha(new.parent/'managed/StrataLint.dll')==proof['gateway_sha256']
def mixed(name,exe,materials):
    folder=out.parent/name
    shutil.copytree(materials.parent,folder,symlinks=False)
    shutil.copy2(exe,folder/exe.name)
    assert sha(folder/exe.name)==sha(exe) and sha(folder/'managed/StrataLint.dll')==sha(materials.parent/'managed/StrataLint.dll')
    return folder/exe.name
prior_selector=mixed('old-select-new-gateway',old,new)
prior_gateway=mixed('new-select-old-gateway',new,old)
reports=out/'reports.nul';reports.write_bytes(b'')
os.environ['TRURETURING_DELTA_SCRIBE_PROJECTION']=str(tool('Meta/local-gate','trureturing-scribe-lean-inputs','trureturing-scribe'))
os.environ['TRURETURING_SCRIBE_CONTENT']=str(tool('Meta/scribe-content','trureturing-scribe-content','trureturing-scribe'))
os.environ['TRURETURING_ADMISSION_REPORT_WORKSPACE']=str(tool('Meta/scoped-report-workspace','trureturing-compiled-judge-runtime'))
os.environ['TRURETURING_ENGINEERING_PROJECT_FILES']=str(tool('.','trureturing-compiled-judge-runtime').parent/'engineering-project-files.txt')
archive=root/'build/tools-releases'/(c['archived_pin']+'.tar.gz')
prefix='INFRASTRUCTURE_FAILURE scoped Lean report is missing roots: '
assert not archive.exists() and not (root/'tools').exists()
switch('pure')
original=compare('single-old',old)
assert original[0]==2 and prefix.encode() in original[2]
for code,exe in [('new',new),('prior-selector',prior_selector),('prior-gateway',prior_gateway)]:
    assert compare('single-'+code,exe)==original
switch('both')
assert compare('source-both',new,command='check-source')[0]==0
for code,exe in [('old',old),('prior-selector',prior_selector),('prior-gateway',prior_gateway)]:
    result=compare('both-'+code,exe);assert result[0]==2 and archive.name.encode() in result[2]
exact=compare('both-new',new)
assert exact[0]==2 and prefix.encode() in exact[2]
def missing(result):
    message,=[line for line in result[2].decode().splitlines() if line.startswith(prefix)]
    return set(message.removeprefix(prefix).split(', '))
for name in ('other','third'):
    switch(name);failure=compare(name,new);assert failure[0]==2 and archive.name.encode() in failure[2]
switch('both')
policy=compare('row-after-lock',new,base='pure')
assert policy[0]==3 and all(rule in policy[1]+policy[2] for rule in (b'SL-003',b'SL-022'))
assert compare('row-after-lock-old',old,base='pure')==policy
selected='D5.S0.Conventions.TotalCode';bundle=out/'scoped-lean-report.json'
env=dict(os.environ,LEAN_REPORT=str(bundle),FULL_BUILD='0',LEAN_NUM_THREADS='1',STRATALINT_CACHE_WRITES='false',STRATALINT_ACCEPT_COLD_BUILD='1')
for target in ('lean-report-prepare','lean-report-scoped'):
    subprocess.run(['make',target,'LEAN_TARGETS='+selected],env=env,check=True)
reports.write_bytes(os.fsencode(bundle)+b'\0')
pop=compare('both-populated',new)
assert pop[0]==2 and missing(pop)==missing(exact)-{selected} and selected in missing(exact)
assert not archive.exists() and not (root/'tools/.release-sha256').exists()
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',refs['head']],check=True)
assert sha(archive)==c['archived_pin']
for label,exe in [('new',new),('old',old),('prior-selector',prior_selector),('prior-gateway',prior_gateway)]:
    assert compare('authenticated-'+label,exe)==pop
archive.rename(out.parent/'protected-historical-archive.tar.gz')
archive.write_bytes(b'corrupt historical archive')
damaged=compare('damaged',new)
assert damaged[0]==2 and b'digest mismatch' in damaged[2]
archive.unlink()
assert not git('status','--porcelain')
(out/'proof.json').write_text(json.dumps(dict(platform=platform.system(),refs=refs,sha256=sha(bundle),bytes=bundle.stat().st_size,root=selected,empty=len(missing(exact)),populated=len(missing(pop)),archive=c['archived_pin'],source=c['source'],rows=rows),indent=2)+'\n')
