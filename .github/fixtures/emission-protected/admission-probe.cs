using System.Collections.Immutable;
using System.Reflection;
using System.Runtime.Loader;

// Invoke the same admission reader used by check-current with an independent,
// bounded root request. The production reader owns snapshot and bundle validation.
var cliPath = Path.GetFullPath(args[0]);
var repository = Path.GetFullPath(args[1]);
var manifest = Path.GetFullPath(args[2]);
var roots = ImmutableArray.Create(args[3]);
var binaries = Path.GetDirectoryName(cliPath)!;
const BindingFlags InternalStatic = BindingFlags.Static | BindingFlags.NonPublic;
AssemblyLoadContext.Default.Resolving += (loader, name) =>
{
    var path = Path.Combine(binaries, name.Name + ".dll");
    return File.Exists(path) ? loader.LoadFromAssemblyPath(path) : null;
};

var cli = AssemblyLoadContext.Default.LoadFromAssemblyPath(cliPath);
var engine = AssemblyLoadContext.Default.LoadFromAssemblyPath(Path.Combine(binaries, "StrataLint.Engine.dll"));
var repositoryReader = engine.GetType("StrataLint.Engine.GitRepositorySnapshotReader", throwOnError: true)!;
var readCurrent = repositoryReader.GetMethod("ReadCurrent", InternalStatic)!;
var raw = readCurrent.Invoke(null, [repository, null, null, null])!;
var decoder = engine.GetType("StrataLint.Engine.SnapshotDecoder", throwOnError: true)!;
var decoded = decoder.GetMethod("Decode", [raw.GetType()])!.Invoke(null, [raw])!;
var snapshot = decoded.GetType().GetProperty("Snapshot")!.GetValue(decoded);
var admission = cli.GetType("StrataLint.Cli.ScopedAdmissionReports", throwOnError: true)!;
var read = admission.GetMethod("Read", InternalStatic)!;
try
{
    _ = read.Invoke(null, [repository, snapshot, roots, manifest]);
    return 0;
}
catch (TargetInvocationException exception)
{
    Console.Error.WriteLine(exception.GetBaseException().Message);
    return 2;
}
