using System.Collections.Immutable;
using System.Diagnostics;
using System.Text.Json;
using StrataLint.Cli;
using StrataLint.Engine;

var root = args[0];
var gateway = new GitRepositoryGateway(root);
var raw = AdmissionRepositoryInputs.ReadCurrent(gateway);
var snapshot = ((SnapshotDecodeOutcome.Decoded)SnapshotDecoder.Decode(raw)).Snapshot;
var baseline = gateway.PrepareSourceOrScope(args[1], raw);
var changes = ScopedAdmissionReports.ChangedPaths(root, args[2], baseline);
var targets = File.ReadAllLines(args[3]).ToImmutableArray();
if (targets.Length != 1060 || targets.Distinct().Count() != targets.Length)
    throw new InvalidDataException("The first ordinary plan batch must have 1060 distinct roots.");
var started = Stopwatch.StartNew();
var parsed = ScopedAdmissionReports.Read(root, snapshot, targets, args[4],
    baseline.GitChangesBeforeReleaseExpansion ?? changes);
if (parsed.Files.Count != 4315)
    throw new InvalidDataException("Unexpected number of verified modules: " + parsed.Files.Count);
Console.WriteLine(JsonSerializer.Serialize(new { modules = parsed.Files.Count, roots = targets.Length, seconds = started.Elapsed.TotalSeconds }));

