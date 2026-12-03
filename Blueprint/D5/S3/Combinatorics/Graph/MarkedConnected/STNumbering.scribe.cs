using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MarkedConnected;

internal sealed class STNumberingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MarkedConnected/STNumbering.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/eventarjan1976stnumbering");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite simple graph with connected vertex deletions admits an st-order along a chosen edge.",
        H("Ear insertion and st-orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("st-order"), DeclarationHandle.Create(Prefix + "STOrderOn"),
                H("An st-order on a vertex set"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For a simple graph G on V, vertices s and t, a subset A of V, and a natural rank function r on V, the structure requires injectivity of r on A, membership of s and t in A, adjacency of s to t, an earlier adjacent vertex in A for each vertex of A other than s, and a later adjacent vertex in A for each vertex of A other than t."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("existence"), DeclarationHandle.Create(Prefix + "exists_stOrder"),
                H("Existence of an st-order"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For any finite vertex type, simple graph G, and adjacent vertices s and t, suppose that for every vertex z the induced graph on the complement of z is preconnected. Then there exists a natural rank function whose st-order is valid on the full vertex set. Start with the edge st. Each component of the unnumbered complement has two distinct attachments to the numbered set, by preconnectivity after deletion of one attachment. Choose a simple path between the attachments through the unnumbered component. Insert its vertices in path order between the two existing ranks. The earlier and later neighbor properties are preserved and the unnumbered set strictly decreases."))),
                DescribeRole.Theorem))));
}
