using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CopsAndRobbers;

internal sealed class CopExtensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/clowzaguia2025copnumber");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A robber extension property gives connectivity and determines exactly which cop team sizes can win.",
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
                DescribeId.Create("cop-extension-capture-iff"),
                DeclarationHandle.Create(Prefix + "connected_and_capture_iff"),
                H("Connectivity and the winning team threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let a simple graph with at least one vertex have an assignment to clique parts. Suppose that for each smaller cop team, each placement, each robber vertex distinct from all cop positions, and each part unoccupied by the cops, the robber can reach a vertex of that part at which no cop can capture on its next move.")),
                    Paragraph(Text("The graph is connected. With no cops, the extension property lets a vertex reach every part in at most one move, so every part is occupied by a vertex. Each part is a clique.")),
                    Paragraph(Text("A team can force finite-horizon capture exactly when its size is at least the number of parts. A smaller team leaves a part unoccupied, and induction on the capture horizon preserves the robber's escape. A large enough team puts one cop in each part and places any extra cops at a fixed vertex. The cop in the robber's part can capture on the first move."))),
                DescribeRole.Theorem)),
        []));
}
