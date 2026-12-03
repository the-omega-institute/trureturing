using System.Reflection;
using System.Text.Json;

var directory = Path.GetDirectoryName(Path.GetFullPath(args[0]))!;
AppDomain.CurrentDomain.AssemblyResolve += (_, e) =>
{
    var dll = Path.Combine(directory, new AssemblyName(e.Name).Name + ".dll");
    return File.Exists(dll) ? Assembly.LoadFrom(dll) : null;
};
var type = Assembly.LoadFrom(args[0]).GetType("StrataLint.Engine.FileMapGlob", true)!;
const BindingFlags statics = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic;
const BindingFlags members = BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic;
var create = type.GetMethod("Create", statics)!;
var match = type.GetMethod("IsMatch", members)!;
Func<string, bool> Glob(string pattern) =>
    match.CreateDelegate<Func<string, bool>>(create.Invoke(null, new object[] {pattern})!);
var sets = JsonDocument.Parse(File.ReadAllText(args[1])).RootElement;
var bare = File.ReadAllBytes(args[2]);
var packed = File.ReadAllBytes(args[3]);
string[] Paths(byte[] data) => System.Text.Encoding.UTF8.GetString(data).Split('\0', StringSplitOptions.RemoveEmptyEntries);
var paths = Paths(bare);
var archive = Paths(packed);
var rows = new List<object>();
foreach (var group in sets.EnumerateObject())
{
    var exclude = group.Value.GetProperty("exclude").EnumerateArray().Select(p => Glob(p.GetString()!)).ToArray();
    foreach (var entry in group.Value.GetProperty("include").EnumerateArray())
    {
        var pattern = entry.GetProperty("pattern").GetString()!;
        var optional = entry.GetProperty("optional").GetBoolean();
        var predicate = Glob(pattern);
        bool Matches(string path) => predicate(path) && !exclude.Any(ex => ex(path));
        rows.Add(new { scope = group.Name, pattern, optional, host = paths.Count(Matches), bundle = archive.Count(Matches) });
    }
}
Console.WriteLine(JsonSerializer.Serialize(rows));
