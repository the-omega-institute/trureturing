using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ForkExactness;

internal sealed class ForkExactHostDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ForkExactness/ExactHost.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Combinatorics/Graph/ForkExactness/ExactHost",
            "Exact hosts for the five-vertex fork.", "evidence-not-specified-by-formal-manifest"),
        H("Exact hosts for the five-vertex fork"),
        Blocks(
            Node("fork", "The fork", "fork",
                "The graph on vertices 0 through 4 has edges 01, 02, 03 and 34.", DescribeRole.Definition),
            Node("fork-spans", "Spanning containment", "Spans",
                "Spanning containment allows an arbitrary permutation of the vertices of the containing graph.", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source)),
            Node("fork-exact-five", "Exactness on five vertices", "ExactFive",
                "The induced graph is isomorphic to the fork or incomparable with it under spanning containment in both directions.", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source)),
            Node("fork-exact-host", "Exact hosts", "Exact",
                "For every embedding of the five labeled vertices into the host, its pullback graph avoids strict graph inclusion with the fork in both directions.", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source)),
            Node("fork-exact-comap", "Induced restrictions", "comap",
                "Composing vertex embeddings shows that exactness is inherited by induced subgraphs.", DescribeRole.Theorem),
            Node("fork-exact-equivalence", "Equivalence of the exactness conditions", "exact_iff_exactFive",
                "A spanning containment test can be made on a relabeled embedding. If that containment cannot be strict, the graphs are isomorphic. An isomorphism forces equal edge counts and therefore rules out either strict inclusion.", DescribeRole.Theorem),
            Node("fork-two-cliques", "Two four-cliques", "twoCliques",
                "The host has a Boolean block label and four vertices per block, with edges between distinct vertices of the same block.", DescribeRole.Definition),
            Node("fork-exact-two-cliques", "An exact host of order eight", "exact_twoCliques",
                "This is the two-clique construction from Theorem 5.1(2) of Caro, Tuza and Zarb. Any copy of the fork would force all five vertices into one block. Conversely, among five vertices in two blocks some block contains three vertices, which form a triangle. The fork has no triangle, so spanning containment fails in both directions.", DescribeRole.Theorem,
                AssessedProvenance.FromLiterature(Source))),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        string prose, DescribeRole role, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
