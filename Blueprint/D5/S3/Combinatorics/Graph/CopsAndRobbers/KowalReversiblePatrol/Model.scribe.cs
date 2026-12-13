using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers.KowalReversiblePatrol;

internal sealed class KowalReversiblePatrolModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CopsAndRobbers/KowalReversiblePatrol/Model.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/kowal2026reversiblepatrol");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a finite connected graph, Kowal's game uses an announced patrol, a blind cop, and a robber policy based on observed play.",
        H("The reversible patrol game"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("kowal-sure-capture"),
                DeclarationHandle.Create(Prefix + "SureAt"),
                H("Sure capture at a given radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("On a finite connected graph, a single legal trace along the announced walk must capture every legal robber policy from every starting vertex. The cop starts at index zero. Each cop move stays at the current index or moves one index along the walk. At index zero, the cop can only stay or move forward. The robber moves first. Capture occurs when the graph distance is at most the given radius on placement or after either individual move, including the intermediate state after the robber moves and before the cop moves."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("kowal-almost-sure-capture"),
                DeclarationHandle.Create(Prefix + "AlmostSureAt"),
                H("Almost-sure capture at a given radius"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("On a finite connected graph, the cop samples a legal trace along one fixed walk. For each legal robber policy and starting vertex, eventual capture at the given radius has probability one."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("kowal-triod-parameters"),
                DeclarationHandle.Create(Prefix + "GraphTriodParameters"),
                H("Largest triod size and minimum eccentricity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("On a finite connected graph, the size is the largest closest-leaf distance among induced triods. The eccentricity uses distances in the connected ambient graph and is minimized over triods attaining that size. Both are zero if no triod exists."))),
                DescribeRole.Definition)),
        []));
}
