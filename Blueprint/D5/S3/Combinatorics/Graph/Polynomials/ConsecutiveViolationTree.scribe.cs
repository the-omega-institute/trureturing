using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class ConsecutiveViolationTreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every positive natural K, some finite simple tree has strict log-concavity violations at K consecutive interior indices.",
        H("Consecutive violations in tree independence polynomials"),
        Blocks(
            Paragraph(Text("Bautista-Ramos, Guillén-Galván and Gómez-Salgado raise this question in the introduction to Linear recurrences for non-log-concave independence polynomials of trees, arXiv:2603.14204v1, DOI 10.1007/s00373-026-03054-4. Section 4.4 gives their consecutive examples.")),
            Node("vertices", "Vertex", "Vertex labels",
                "For all natural l and m, the labels distinguish two hubs, two vertices in each of l arms, and seven vertices in each of m paths.",
                DescribeRole.Definition),
            Node("graph", "graph", "Edges of the construction",
                "Join the hubs v and w. Attach each two-edge arm to w and join v to vertex 3 in each zero-indexed seven-vertex path.",
                DescribeRole.Definition),
            Node("tree", "graph_isTree", "The labelled graph is a tree",
                "For all natural l and m, following parent edges decreases distance to v, so each vertex reaches v. The nonroot labels are in bijection with the edges. Connectivity and this edge count give the tree property.",
                DescribeRole.Theorem),
            Node("reflection", "reflected_coefficients", "Independence number and reflected coefficients",
                "For all natural l and m, the graph has independence number N=l+1+4m. For every natural r at most N, the coefficient at r of reflectedPolynomial(l,m) equals the number of independent vertex sets of size N−r. The calculation splits the finite sum by occupancy at v and w, factors it over the remaining components, and uses the independent-set counts of the seven-vertex path and of its middle-vertex deletion. Reflection at N gives the candidate polynomial. Its strictly positive constant term certifies the existence of a set of size N, and the degree bound excludes larger sets.",
                DescribeRole.Theorem),
            Node("result", "exists_tree_consecutive_violations", "Arbitrarily many consecutive violations",
                "For every positive natural K there exist a finite simple tree G and a natural b with 0<b and b+K−1<α(G), such that a(b+h)^2<a(b+h−1)a(b+h+1) for every h in Fin K, where a(i) counts the independent vertex sets of size i and α(G) is their largest possible size. Choose l=15·5^K and take one copy count m large enough for simultaneous determinant positivity and the index bound. Reverse the block of reflected indices to obtain the stated increasing block of original indices.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string declaration, string title, string prose,
        DescribeRole role) => Describe.Lean(
            DescribeId.Create("consecutive-violation-tree-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
