using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers;

internal sealed class CopExtensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/clowzaguia2025copnumber");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A robber extension property gives connectivity and excludes winning placements with fewer cops than clique parts.",
        H("Cop–robber escape on clique partitions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cop-extension-capture"),
                DeclarationHandle.Create(Prefix + "CanForceCapture"),
                H("Finite-horizon capture"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a natural number of cops, there is one initial placement such that for every initial robber vertex some finite capture horizon succeeds. All cops move simultaneously before the robber. Each player may pass or follow an edge. Capture occurs when a cop occupies the robber's vertex."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cop-extension-no-small-capture"),
                DeclarationHandle.Create(Prefix + "connected_and_no_small_capture"),
                H("Connectivity and escape from smaller teams"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let a simple graph have a surjective assignment to a positive number of clique parts. Suppose that for each smaller cop team, each placement, each robber vertex distinct from all cop positions, and each part unoccupied by the cops, the robber can reach a vertex of that part at which no cop can capture on its next move.")),
                    Paragraph(Text("The graph is connected, and no smaller cop team can force capture in the finite-horizon game. With no cops, the extension property lets a vertex reach any part in at most one move. Within a part every pair of distinct vertices is adjacent. For a smaller team some part is unoccupied, and induction on the capture horizon preserves the robber's ability to escape."))),
                DescribeRole.Theorem)),
        []));
}
