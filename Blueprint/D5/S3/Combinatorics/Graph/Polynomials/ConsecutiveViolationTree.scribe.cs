using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class ConsecutiveViolationTreeDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/Asymptotics/bautistaramos2026linear");
    private const string Prefix = "D5/S3/Combinatorics/Graph/Polynomials/ConsecutiveViolationTree.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every positive natural K, some finite simple tree has strict log-concavity violations at K consecutive interior indices.",
        H("Consecutive violations in tree independence polynomials"),
        Blocks(
            Paragraph(Text("In the introduction to Linear recurrences for non-log-concave independence polynomials of trees, Bautista-Ramos, Guillén-Galván and Gómez-Salgado write, ‘Our methods suggest that arbitrarily many consecutive violations are possible.’ The final paragraph of Section 4.4 gives a finite family with five consecutive violations. The determinant estimate below yields a block of any prescribed positive length K with the arm count fixed at 15·5^K and every sufficiently large copy count m. See arXiv:2603.14204v1, pp. 1 and 12, DOI 10.1007/s00373-026-03054-4.")),
            Node("vertices", "Vertex", "Vertex labels",
                "For all natural l and m, the labels distinguish two hubs, two vertices in each of l arms, and seven vertices in each of m paths.",
                DescribeRole.Definition),
            Node("graph", "graph", "Edges of the construction",
                "Join the hubs v and w. Attach each two-edge arm to w and join v to vertex 3 in each zero-indexed seven-vertex path. This is the k=2, n=1 case of the tree family in Theorem 4.11 of Bautista-Ramos, Guillén-Galván and Gómez-Salgado. Their base tree is T₁,ℓ with root v. Each scale graph Z₂(S₂,₁) is a seven-vertex path rooted at its middle. See arXiv:2603.14204v1, pp. 1–2 and 10.",
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Paper)),
            Node("tree", "graph_isTree", "The labelled graph is a tree",
                "For all natural l and m, following parent edges decreases distance to v, so each vertex reaches v. The nonroot labels are in bijection with the edges. Connectivity and this edge count give the tree property.",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(Paper)),
            Node("reflection", "reflected_coefficients", "Independence number and reflected coefficients",
                "For all natural l and m, the graph has independence number N=l+1+4m by the specialization of Theorem 4.11(i). Part (ii) gives the reflected factorization by occupancy at v. The formal proof derives this factorization with finite independent-set sums and shows that, for every natural r at most N, coefficient r of reflectedPolynomial(l,m) counts independent sets of size N−r. The private lemmas countPolynomial_delete and coeff_countPolynomial are rational-polynomial variants of the frozen HardCore results partition_delete and coeff_independencePolynomial_eq_card_indepSetFinset. They serve the graph factorization and the coefficient bridge, respectively. The positive reflected constant term certifies a set of size N, and the degree bound excludes larger sets.",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(Paper)),
            Node("result", "exists_tree_consecutive_violations", "Arbitrarily many consecutive violations",
                "For every positive natural K there exist a finite simple tree G and a natural b with 0<b and b+K−1<α(G), such that a(b+h)^2<a(b+h−1)a(b+h+1) for every h in Fin K, where a(i) counts the independent vertex sets of size i and α(G) is their largest possible size. Choose l=15·5^K and take one copy count m large enough for simultaneous determinant positivity and the index bound. Reverse the block of reflected indices to obtain the stated increasing block of original indices.",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Paper),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("bautista-ramos-guillen-galvan-gomez-salgado-2026-consecutive-violations"),
                    ResolutionKind.Proved))),
        []));

    private static DocumentBlock Node(string id, string declaration, string title, string prose,
        DescribeRole role, AssessedProvenance? provenance = null,
        OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create("consecutive-violation-tree-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role, resolution);
}
