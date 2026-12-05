from pathlib import Path
import hashlib,json,os,platform,subprocess
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out.mkdir(exist_ok=True)
fixture=out.parent/'reg-boundary-probe'
fixture.mkdir()
(fixture/'Program.cs').write_text('using System.Collections;\nusing System.Linq.Expressions;\nusing System.Reflection;\nusing System.Runtime.ExceptionServices;\nusing System.Runtime.Loader;\nusing System.Text.Json;\nconst BindingFlags All = BindingFlags.Static | BindingFlags.Instance | BindingFlags.NonPublic | BindingFlags.Public;\nvar managed = args[2];\nAssemblyLoadContext.Default.Resolving += (context, name) => {\n    var file = Path.Combine(managed, name.Name + ".dll");\n    return File.Exists(file) ? context.LoadFromAssemblyPath(file) : null;\n};\nvar cli = Assembly.LoadFrom(Path.Combine(managed, "StrataLint.dll"));\nvar engine = Assembly.LoadFrom(Path.Combine(managed, "StrataLint.Engine.dll"));\nobject Call(Type t, string method, object? instance, params object?[] values) {\n    try { return t.GetMethod(method, All)!.Invoke(instance, values)!; }\n    catch (TargetInvocationException e) when (e.InnerException != null) { ExceptionDispatchInfo.Capture(e.InnerException).Throw(); throw; }\n}\nvar gatewayType = cli.GetType("StrataLint.Cli.GitRepositoryGateway", true)!;\nvar gateway = Activator.CreateInstance(gatewayType, All, null, [args[0]], null)!;\nvar raw = Call(cli.GetType("StrataLint.Cli.AdmissionRepositoryInputs",true)!, "ReadCurrent", null, gateway);\nvar snapshot = Call(cli.GetType("StrataLint.Cli.ProductionCliEnvironment",true)!, "Decode", null, raw);\nvar provider = cli.GetType("StrataLint.Cli.CurrentRegInterface");\nvar boundary = engine.GetType("StrataLint.Engine.RegImplementationBoundary",true)!;\ntry {\n    var edges = provider is null\n        ? (IEnumerable)Call(boundary, "Collect", null, snapshot, false)\n        : (IEnumerable)Call(boundary, "CollectCurrent", null, snapshot,\n            Expression.Lambda(typeof(Func<>).MakeGenericType(snapshot.GetType()),\n                Expression.Call(provider.GetMethod("Read", All)!, Expression.Constant(args[0]),\n                    Expression.Constant(snapshot))).Compile());\n    Console.WriteLine(JsonSerializer.Serialize(new { supplied = provider != null, edges=edges.Cast<object>().Select(e => e.ToString()).Order().ToArray() }));\n} catch (Exception error) when (error is FormatException or InvalidDataException) {\n    Console.WriteLine(JsonSerializer.Serialize(new { supplied = provider != null, diagnostic=error.Message }));\n}\n')
(fixture/'Probe.csproj').write_text('<Project Sdk="Microsoft.NET.Sdk">\n  <PropertyGroup>\n    <OutputType>Exe</OutputType>\n    <TargetFramework>net10.0</TargetFramework>\n    <ImplicitUsings>enable</ImplicitUsings>\n    <Nullable>enable</Nullable>\n    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>\n    <UseAppHost>false</UseAppHost>\n  </PropertyGroup>\n  <ItemGroup><Compile Include="Program.cs" /></ItemGroup>\n</Project>\n')
subprocess.run(['dotnet','build',str(fixture/'Probe.csproj'),'-c','Release','--nologo','-p:UseSharedCompilation=false','-m:1'],cwd=root,check=True)
probe=fixture/'bin/Release/net10.0/Probe.dll'
refs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback','reg_rollback','forbidden')}
c=json.loads(os.environ['HISTORY_CANDIDATE'])
os.environ.update({'MISE_TRUSTED_CONFIG_PATHS':str(root),'MISE_CEILING_PATHS':str(root.parent),'DOTNET_EnableDiagnostics':'0'})
rows={}
def binary():
    return Path(subprocess.check_output(['mise','-q','-C','Meta/current-admission','exec','http:trureturing-admission','--','sh','-c','command -v trureturing-admission'],text=True).strip())
def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
arch='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
for label in ('retired','rollback','reg_rollback','forbidden','head'):
    ref=refs[label]
    subprocess.run(['git','switch','--quiet','--detach',ref],check=True)
    assert not subprocess.check_output(['git','status','--porcelain'])
    exe=binary();managed=exe.parent/'managed'
    assert sha(exe)==(c['rollback_native'][arch]['middle'] if label=='rollback' else c['native'][arch]['executable_sha256'])
    if label=='head':
        subprocess.run(['make','install-tools'],check=True)
        archive=root/'build/tools-releases'/(c['archived_pin']+'.tar.gz')
        assert sha(archive)==c['archived_pin']
    else:
        assert not (root/'Meta/tools-release.json').exists() and not list((root/'build/tools-releases').glob('*.tar.gz')) and not (root/'tools').exists()
    result=subprocess.run(['dotnet','exec','--runtimeconfig',str(managed/'StrataLint.runtimeconfig.json'),'--depsfile',str(managed/'StrataLint.deps.json'),str(probe),str(root),ref,str(managed)],check=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    row=json.loads(result.stdout)
    rows[label]=row
    (out/(label+'.err')).write_bytes(result.stderr)
    (out/'results.json').write_text(json.dumps(dict(refs=refs,platform=platform.system(),rows=rows),indent=2)+'\n')
    print(label,repr(row)[:350],flush=True)
    if label in ('retired','head'):assert row['edges']==[]
    elif label=='rollback':assert not row['supplied'] and 'missing package dependency LeanInformationAuditInterface.' in row['diagnostic']
    elif label=='reg_rollback':assert row['supplied'] and 'usage:' in row['diagnostic']
    else:
        edge,=row['edges'];assert c['sourcepath'] in edge and 'import:LeanInformationAudit.Suspicious' in edge

(root/'tools').rename(out.parent/'reg-installed-tools')
(root/'build/tools-releases').rename(out.parent/'reg-installed-archives')
"""Compare the installed protected delta readers at the real public gate's report boundary."""
from pathlib import Path
import hashlib,json,os,platform,subprocess
root=Path.cwd()
out=Path(os.environ['RUNNER_TEMP'])/'test-scope-replay'
out=out/'protected-report'
out.mkdir(exist_ok=True)
c=json.loads(os.environ['HISTORY_CANDIDATE'])
refs={k:os.environ['HOST_'+k.upper()] for k in ('base','head','retired','rollback','historical')}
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
middle=tool('Meta/current-admission','trureturing-admission')
switch('historical')
old=tool('Meta/current-admission','trureturing-admission')
switch('retired')
new=tool('Meta/current-admission','trureturing-admission')
native=c['native']['macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64']
arch='macos-aarch64' if platform.system()=='Darwin' else 'linux-aarch64'
assert sha(new)==native['executable_sha256'] and sha(old)==c['rollback_native'][arch]['older']
assert sha(middle)==c['rollback_native'][arch]['middle']
assert sha(new.parent/'managed/StrataLint.dll')==sha(old.parent/'managed/StrataLint.dll')
assert sha(middle.parent/'managed/StrataLint.dll')!=sha(new.parent/'managed/StrataLint.dll')
assert sha(new)!=sha(old)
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
os.environ['TRURETURING_SCRIBE_PROJECTION']=os.environ['TRURETURING_DELTA_SCRIBE_PROJECTION']
scope_commands={'source':['check-source','--current','--protected-base',refs['head']],
                'current':['check-current','--changed-paths-from',changed,'--scope-base',refs['head']],
                'authority':['gate-authority','--check']}
for name,command in scope_commands.items():
    run('retired-'+name,new,command)
assert rows['retired-source']['exit']==rows['retired-authority']['exit']==0
assert json.loads((out/'retired-source.out').read_bytes())['executed']==['SL-003','SL-015']
assert not any(c['archived_pin']+'.tar.gz' in message for message in rows['retired-current']['diagnostics'])
args=['check-delta','--protected-base',refs['head'],'--changed-paths-from',changed,'--scoped-reports-from',reports]
first=run('clean',new,args)
assert first.returncode==2
message,=rows['clean']['diagnostics']
prefix='INFRASTRUCTURE_FAILURE scoped Lean report is missing roots: '
assert message.startswith(prefix) and len(set(message[len(prefix):].split(', ')))>0
assert not (root/'tools').exists() and not (root/'build/tools-releases').exists()
rollback=run('previous-on-clean',old,args)
assert rollback.returncode==2 and any(c['archived_pin']+'.tar.gz' in msg for msg in rows['previous-on-clean']['diagnostics'])
# Use the ordinary Make report producer so the reader authenticates the original
# report, its materials and its provenance before checking release coverage.
selected = 'D5.S0.Conventions.TotalCode'
empty_roots = set(message.removeprefix(prefix).split(', '))
assert selected in empty_roots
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
intermediate=run('intermediate-generated',middle,args)
assert intermediate.returncode==2 and any(c['archived_pin']+'.tar.gz' in msg for msg in rows['intermediate-generated']['diagnostics'])
expected_report = sha(bundle)
original_report = bundle.read_bytes()
bundle.write_bytes(original_report+b' ')
try:
    tampered = run('tampered-content',new,args)
    assert tampered.returncode == 2 and rows['tampered-content']['diagnostics'] != rows['populated']['diagnostics']
finally:
    bundle.write_bytes(original_report)
assert not (root/'tools/.release-sha256').exists() and not list((root/'build/tools-releases').glob('*.tar.gz'))
generated_tools=(root/'tools').is_dir()
old_generated=run('rollback-generated',old,args)
assert old_generated.returncode==2 and c['archived_pin']+'.tar.gz' in rows['rollback-generated']['diagnostics'][0]
# Preserve the exact real workspace in place for the authenticated controls.
archive=root/'build/tools-releases'/(c['archived_pin']+'.tar.gz')
subprocess.run(['python3','-I','-B','.github/scripts/install-tools.py','--cache-revision',refs['head']],check=True)
assert sha(archive)==c['archived_pin'] and not (root/'tools/.release-sha256').exists()
run('authenticated',new,args)
assert rows['authenticated']==rows['populated']
run('intermediate-authenticated',middle,args)
assert rows['intermediate-authenticated']==rows['populated']
run('previous-authenticated',old,args)
assert rows['previous-authenticated']==rows['populated']
for name,command in scope_commands.items():
    run('archived-'+name,new,command)
    assert rows['archived-'+name]==rows['retired-'+name]

archive.rename(out.parent/'original-protected-report-archive.tar.gz')
archive.write_bytes(b'corrupt historical archive')
damaged=run('damaged',new,args)
assert damaged.returncode==2 and 'digest mismatch' in rows['damaged']['diagnostics'][0]
archive.unlink()
run('restored',new,args)
assert rows['restored']==rows['populated']
assert not git('status','--porcelain') and sha(bundle)==expected_report
(out/'report-control.json').write_text(json.dumps(dict(platform=platform.system(),root=selected,retired=refs['retired'],
 report_sha256=sha(bundle),report_bytes=bundle.stat().st_size,generated_tools=generated_tools,empty_missing=len(empty_roots),populated_missing=len(remaining)),indent=2)+'\n')
