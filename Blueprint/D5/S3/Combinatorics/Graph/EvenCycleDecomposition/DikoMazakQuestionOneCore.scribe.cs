using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EvenCycleDecomposition;

internal sealed class DikoMazakQuestionOneCoreDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/EvenCycleDecomposition/DikoMazakQuestionOneCore.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/diko2026even");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two simple regular graphs with even edge counts remain connected after any single vertex deletion.",
        H("The graph witnesses for Diko–Mazák Question 1"),
        Blocks(
            Paragraph(Text("Each of the five blocks consists of a center and four disjoint gadgets. "
                + "Each edge of the complete graph on the centers pairs two gadgets and joins their terminals. "
                + "Strictly increasing endpoint pairs store the undirected edges.")),
            Theorem("regular", "regular", "Regularity",
                "The graph at degree six has 150 vertices of degree six, and the graph at degree eight has 190 vertices of degree eight."),
            Theorem("edge-count", "edgeFinset_card", "Edge counts",
                "The degree sum counts each edge twice, giving 450 edges in degree six and 760 in degree eight."),
            Theorem("connected-delete", "connected_delete", "Connectivity after deleting any vertex",
                "At each offset within a block, one of two spanning trees has a leaf at that offset. "
                + "The parent edges and strictly decreasing depths certify the paths to the root that survive removal of the leaf. "
                + "Rotation of the five blocks is a graph automorphism that carries the leaf to any vertex at the same offset."))));

    private static DocumentBlock Theorem(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
