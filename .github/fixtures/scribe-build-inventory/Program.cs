using System.Reflection;
using System.Text.Json;
using StrataLint.Engine;
using StrataLint.Scribe;

var engine = typeof(RepositorySnapshot).Assembly;
var scribe = typeof(StatementProjectionReconciliation).Assembly;
const BindingFlags statics = BindingFlags.Static | BindingFlags.NonPublic;
try
{
    var git = engine.GetType("StrataLint.Engine.GitRepositorySnapshotReader", true)!;
    var read = git.GetMethod("ReadCurrent", statics)!;
    Func<string, bool> include = path => path.StartsWith("Meta/") || path.EndsWith(".csproj") || path.EndsWith(".cs") || path == "lean-report-inputs.json";
    var raw = (RawRepositorySnapshot)read.Invoke(null, [args[0], include, null, null])!;
    var snapshot = ((SnapshotDecodeOutcome.Decoded)SnapshotDecoder.Decode(raw)).Snapshot;
    var published = scribe.GetType("StrataLint.Scribe.PublishedScribeInputs", true)!;
    var sources = (IReadOnlySet<string>)published.GetMethod("Read", statics)!.Invoke(null, [snapshot])!;
    var projects = sources.Where(source => source.EndsWith(".csproj", StringComparison.Ordinal)).ToHashSet(StringComparer.Ordinal);
    var reader = engine.GetType("StrataLint.Engine.EngineeringProjectRegistry", true)!;
    var methods = reader.GetMethods(statics).Where(m => m.Name == "Read" && m.GetParameters()[0].ParameterType == typeof(RepositorySnapshot));
    var bound = args[1] == "published";
    var method = methods.Single(m => m.GetParameters().Length == (bound ? 2 : 1));
    var registry = method.Invoke(null, bound ? [snapshot, projects] : [snapshot])!;
    var inputs = (IReadOnlySet<string>)reader.GetMethod("ProjectInputs", BindingFlags.Instance | BindingFlags.NonPublic)!.Invoke(registry,
        [new[] { "tools/StrataLint.Lean/StrataLint.Lean.csproj" }, snapshot.Files.Keys.Select(p => p.Value), Array.Empty<string>()])!;
    Console.WriteLine(JsonSerializer.Serialize(new {
        sources = sources.Order(StringComparer.Ordinal), registered = ((System.Collections.ICollection)reader.GetProperty("Projects", BindingFlags.Instance | BindingFlags.NonPublic)!.GetValue(registry)!).Count,
        inputs = inputs.Order(StringComparer.Ordinal), localProjectCount = snapshot.Files.Keys.Count(p => p.Value.EndsWith(".csproj"))
    }));
}
catch (TargetInvocationException e) when (e.InnerException is InvalidDataException)
{
    Console.Error.WriteLine(e.InnerException.Message);
    return 2;
}
return 0;
