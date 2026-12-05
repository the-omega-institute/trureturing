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
    assert sha(exe)==c['native'][arch]['previous_executable_sha256' if label=='rollback' else 'executable_sha256']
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
