using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness;

internal sealed class SixVertexTreesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module,
            "Three five-cliques give a common exact host for three six-vertex trees.",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Combinatorics.SimpleGraph.Copy")),
        H("A common exact host of order fifteen"),
        Blocks(
            Node("six-vertex-tree-pattern", "The three trees", "graph", DescribeRole.Definition,
                "The broom has edges 01, 02, 03, 04 and 45. The double star has edges 01, 02, 03, 14 and 15. " +
                "The spider has edges 01, 12, 23, 04 and 05, so its three legs have lengths three, one and one."),
            Node("three-five-cliques", "The host graph", "host", DescribeRole.Definition,
                "The host is the disjoint union of three cliques of order five."),
            Node("three-tree-exact-host", "Exactness at order fifteen", "exact_host", DescribeRole.Theorem,
                "For each listed tree, every induced six-vertex graph of the fifteen-vertex host is incomparable " +
                "with the tree under spanning containment up to relabeling. Its five edges connect the " +
                "pattern, so a copy would have to lie in a single five-vertex clique. For the reverse " +
                "containment, each tree has four independent vertices. Their preimages would have to occupy " +
                "four different host cliques, but there are only three. This is the lower-bound construction " +
                "of Caro, Tuza and Zarb, Theorem 5.1(2).",
                AssessedProvenance.FromLiterature(Source)))));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
