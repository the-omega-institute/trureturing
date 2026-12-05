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
                    Paragraph(Text("Let a simple graph on a nonempty vertex type have an assignment to k clique parts. For every natural number m smaller than k, including zero, suppose that for every placement of m cops, every robber vertex distinct from all cop positions, and every part unoccupied by the cops, the robber can stay put or follow one edge to a vertex in that part. At that vertex no cop can capture on its next move.")),
                    Paragraph(Text("The graph is connected. With zero cops, extension gives a legal step from any vertex to every part. In particular each part contains a vertex. To reach a given vertex, first step into its part, then use the clique property to reach it.")),
                    Paragraph(Text("For every natural number m, a team of size m can force finite-horizon capture exactly when m is at least k. After a smaller team's initial placement, extension into an unoccupied part gives a safe robber start. At each round, safety prevents immediate capture, and extension after the cop moves restores safety. Induction rules out capture within every finite horizon. A large enough team puts one cop in each part and places any extra cops at a fixed vertex. The cop in the robber's part can capture within one move.")),
                    Paragraph(Text("The need for each hypothesis follows directly from the definitions. With one part on an empty vertex type, the clique and extension conditions hold vacuously, while connectedness requires a vertex. With one part on two nonadjacent vertices, extension holds by staying put against zero cops, while the graph is disconnected. With two singleton parts on two adjacent vertices, the parts are cliques and one cop wins, so the threshold can fail without extension."))),
                DescribeRole.Theorem)),
        []));
}
