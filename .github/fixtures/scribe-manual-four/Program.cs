using System.Text.Json;
Console.WriteLine(JsonSerializer.Serialize(new { cwd = Directory.GetCurrentDirectory(), report = Environment.GetEnvironmentVariable("STRATALINT_LEAN_REPORT"), args }));
return int.Parse(Environment.GetEnvironmentVariable("SCRIBE_FIXTURE_EXIT") ?? "0");
