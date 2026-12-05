"""Exercise each reader on the same published admission and isolated repository."""
from pathlib import Path
import copy
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys

root = Path.cwd()
suite = Path(__file__).resolve().parent
(suite/'Inspect.cs').write_text('using System.Collections;\nusing System.Reflection;\nusing System.Runtime.ExceptionServices;\nusing System.Runtime.Loader;\nusing System.Security.Cryptography;\nusing System.Text.Json;\n\nconst BindingFlags All = BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.Static | BindingFlags.Instance;\nconst string ProjectPath = "Meta/engineering-projects.json";\nconst string ChecksPath = "Meta/ci-checks.json";\nvar managed = Path.GetFullPath(args[0]);\nvar root = Path.GetFullPath(args[1]);\nAssemblyLoadContext.Default.Resolving += (ctx, name) =>\n    File.Exists(Path.Combine(managed, name.Name + ".dll"))\n        ? ctx.LoadFromAssemblyPath(Path.Combine(managed, name.Name + ".dll")) : null;\nType TypeOf(string dll, string name) =>\n    Assembly.LoadFrom(Path.Combine(managed, dll + ".dll")).GetType(name, true)!;\nobject Invoke(Type type, string name, params object?[] inputs)\n{\n    var method = type.GetMethods(All).Single(m => m.Name == name\n        && m.GetParameters().Length == inputs.Length\n        && m.GetParameters().Zip(inputs).All(p => p.Second == null || p.First.ParameterType.IsInstanceOfType(p.Second)));\n    try { return method.Invoke(null, inputs)!; }\n    catch (TargetInvocationException e) when (e.InnerException != null)\n    { ExceptionDispatchInfo.Capture(e.InnerException).Throw(); throw; }\n}\nobject? Property(object value, string name) => value.GetType().GetProperty(name, All)!.GetValue(value);\nstring Digest(string value) => Convert.ToHexStringLower(SHA256.HashData(System.Text.Encoding.UTF8.GetBytes(value)));\nobject Capture(Func<object> action)\n{\n    try { return action(); }\n    catch (InvalidDataException e) { return new { error = e.Message }; }\n}\nvar gateway = Activator.CreateInstance(TypeOf("StrataLint", "StrataLint.Cli.GitRepositoryGateway"),\n    All, null, [root], null)!;\nvar raw = Invoke(TypeOf("StrataLint","StrataLint.Cli.AdmissionRepositoryInputs"), "ReadCurrent", gateway);\nvar snapshot = Invoke(TypeOf("StrataLint","StrataLint.Cli.ProductionCliEnvironment"), "Decode", raw);\nvar policy = Invoke(TypeOf("StrataLint.Configuration","StrataLint.Configuration.RepositoryPolicyLoader"), "Load", snapshot);\nvar context = Invoke(TypeOf("StrataLint.Engine","StrataLint.Engine.CurrentRuleContext"), "CreateWithoutLean",\n    snapshot, Property(policy, "Policy"), null, null);\nvar registry = TypeOf("StrataLint.Engine","StrataLint.Engine.EngineeringProjectRegistry");\nvar materials = TypeOf("StrataLint.Engine","StrataLint.Engine.RegisteredCheckMaterials");\nvar rules = TypeOf("StrataLint.Engine","StrataLint.Engine.RepositoryRules");\nvar schema = Capture(() => {\n    var manifest = Invoke(registry, "ValidateManifest", File.ReadAllText(Path.Combine(root, ProjectPath)));\n    return new { projects = ((Array)Property(manifest, "Projects")!).Length };\n});\nvar selected = Capture(() => {\n    var files = (IEnumerable)Invoke(materials, "Read", snapshot, "SL-015", managed);\n    var entry = files.Cast<object>().SingleOrDefault(f => Property(f, "Path")!.ToString() == ProjectPath);\n    return new { included = entry != null, digest = entry == null ? null : Digest((string)Property(entry, "Text")!) };\n});\nvar findings = ((IEnumerable)Invoke(rules, "ValidateRegisteredFormulas", context, managed))\n    .Cast<object>().Select(f => new { path = (string)Property(f, "Path")!, message = (string)Property(f, "Message")! })\n    .Where(f => f.path == ProjectPath || f.path == ChecksPath).ToArray();\nConsole.WriteLine(JsonSerializer.Serialize(new { schema, selected, findings }));\n')
(suite/'Inspect.csproj').write_text('<Project Sdk="Microsoft.NET.Sdk">\n  <PropertyGroup>\n    <OutputType>Exe</OutputType>\n    <TargetFramework>net10.0</TargetFramework>\n    <ImplicitUsings>enable</ImplicitUsings>\n    <Nullable>enable</Nullable>\n    <EnableDefaultCompileItems>false</EnableDefaultCompileItems>\n    <UseAppHost>false</UseAppHost>\n  </PropertyGroup>\n  <ItemGroup><Compile Include="Inspect.cs" /></ItemGroup>\n</Project>\n')
out = Path(os.environ["RUNNER_TEMP"]) / "test-scope-replay"
out.mkdir(exist_ok=True)
project_path = "Meta/engineering-projects.json"
checks_path = "Meta/ci-checks.json"
base = os.environ["TEST_HOST_CANDIDATE"]
def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()
assert git("rev-parse", "HEAD") == base and not git("status", "--porcelain")
assert not (root/"Meta/tools-release.json").exists()
def tool(config, name, executable=None):
    executable = executable or name
    return Path(subprocess.check_output(["mise","-q","-C",config,"exec","http:"+name,"--",
        "sh","-ec",'command -v "$1"',"sh",executable],text=True).strip())

if "LOCAL_INSPECT_MANAGED" in os.environ:
    managed = Path(os.environ["LOCAL_INSPECT_MANAGED"])
else:
    program = tool("Meta/current-admission","trureturing-admission")
    managed = program.parent/"managed"
    projects = tool(".","trureturing-compiled-judge-runtime").parent/"engineering-project-files.txt"
    assert projects.is_file()
    os.environ["TRURETURING_ENGINEERING_PROJECT_FILES"] = str(projects)
    os.environ["TRURETURING_SCRIBE_PROJECTION"] = str(tool("Meta/local-gate","trureturing-scribe-lean-inputs","trureturing-scribe"))
    os.environ["TRURETURING_REG_CONFIG_DIR"] = str(root/".config/mise/conf.d")
assert managed.parent.name == "0.1.0-alpha.17.pr.130"
probe = out.parent/"engineering-probe"
probe.mkdir(exist_ok=True)
for filename in ("Inspect.cs","Inspect.csproj"):
    shutil.copyfile(suite/filename,probe/filename)
subprocess.run(["dotnet","build",probe/"Inspect.csproj","-c","Release","--nologo",
    "-p:UseSharedCompilation=false","-m:1"],check=True)
dll = probe/"bin/Release/net10.0/Inspect.dll"
project_bytes = Path(project_path).read_bytes()
checks_bytes = Path(checks_path).read_bytes()
empty = out/"reports.nul"
empty.write_bytes(b"")
rows = {}
for case in ("baseline","invalid-version","invalid-formula","excluded-formula","missing-material","restored"):
    project = json.loads(project_bytes)
    checks = json.loads(checks_bytes)
    material, = [x for x in checks["checks"] if x["id"] == "SL-015"]
    missing = "Meta/missing-engineering-probe.json"
    if case == "invalid-version":
        project["version"] = 200
    if case in ("invalid-formula","excluded-formula"):
        project["formula"] = 7
    if case == "excluded-formula":
        material["material_excludes"].append(project_path)
    if case == "missing-material":
        material["materials"].append(missing)
    def written(value, original):
        return original if value == json.loads(original) else (json.dumps(value,indent=2)+"\n").encode()
    Path(project_path).write_bytes(written(project,project_bytes))
    Path(checks_path).write_bytes(written(checks,checks_bytes))
    git("add","--",project_path,checks_path)
    changed = out/(case+".nul")
    paths = [project_path] if case != "missing-material" else [checks_path]
    changed.write_bytes(b"\0".join(os.fsencode(x) for x in paths)+b"\0")
    controls = {}
    if "LOCAL_INSPECT_MANAGED" not in os.environ:
        for name, tail in [("source",["check-source","--current"]),("current",["check-current",
                "--changed-paths-from",str(changed),"--scoped-reports-from",str(empty)])]:
            run = subprocess.run([program,*tail],capture_output=True)
            (out/f"{case}-{name}.out").write_bytes(run.stdout)
            (out/f"{case}-{name}.err").write_bytes(run.stderr)
            controls[name] = dict(exit=run.returncode)
    result = subprocess.run(["dotnet","exec","--runtimeconfig",managed/"StrataLint.runtimeconfig.json",
       "--depsfile",managed/"StrataLint.deps.json",dll,managed,root],capture_output=True)
    (out/f"{case}-inspect.err").write_bytes(result.stderr)
    if result.returncode:
        raise RuntimeError(result.stderr.decode()[-1800:])
    row = json.loads(result.stdout)
    rows[case] = dict(inspect=row,commands=controls)
    (out/"measurements.json").write_text(json.dumps(dict(base=base,platform=platform.system(),rows=rows),indent=2)+"\n")
    print(case, row, controls, flush=True)
    schema, selected, findings = row["schema"], row["selected"], row["findings"]
    if case in ("baseline","restored","missing-material"):
        assert schema["projects"] == len(project["projects"]) > 0
    elif case == "invalid-version":
        assert "invalid engineering project registration version" in schema["error"]
    else:
        assert "formula" in schema["error"]
    if case == "excluded-formula":
        assert selected == {"included":False,"digest":None} and not findings
    elif case == "missing-material":
        assert missing in selected["error"]
        finding, = findings
        assert finding["path"] == checks_path and missing in finding["message"]
    else:
        assert selected == {"included":True,"digest":hashlib.sha256(Path(project_path).read_bytes()).hexdigest()}
        expected = [{"path":project_path,"message":"formula and refs must be string/object"}] if case == "invalid-formula" else []
        assert findings == expected
assert Path(project_path).read_bytes() == project_bytes and Path(checks_path).read_bytes() == checks_bytes
assert not git("status","--porcelain") and rows["baseline"] == rows["restored"]
(out/"completed.json").write_text(json.dumps(dict(base=base,platform=platform.system(),rows=rows),indent=2)+"\n")
