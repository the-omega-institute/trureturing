using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness;

internal sealed class SixVertexTreesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three five-cliques give a common exact host for three six-vertex trees.",
        H("A common exact host of order fifteen"),
        Blocks(
            Node("six-vertex-tree-pattern", "The three trees", "Pattern", DescribeRole.Definition,
                "The broom has edges 01, 02, 03, 04 and 45. The double star has edges 01, 02, 03, 14 and 15. " +
                "The spider has edges 01, 12, 23, 04 and 05, so its three legs have lengths three, one and one."),
            Node("three-five-cliques", "The host graph", "host", DescribeRole.Definition,
                "The host is the disjoint union of three cliques of order five."),
            Node("three-tree-exact-host", "Exactness at order fifteen", "exact_host", DescribeRole.Theorem,
                "Each of the three trees is connected. A copy in the host would therefore lie in a single " +
                "five-vertex clique, which cannot hold six vertices. Conversely, an induced six-vertex graph " +
                "of the host either contains a triangle or consists of three disjoint edges. Each tree is " +
                "triangle-free and has matching number two, so neither type can be contained in a tree. " +
                "This gives the common lower bound in Question 1 of Caro, Tuza and Zarb.",
                AssessedProvenance.FromLiterature(Source)))));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
