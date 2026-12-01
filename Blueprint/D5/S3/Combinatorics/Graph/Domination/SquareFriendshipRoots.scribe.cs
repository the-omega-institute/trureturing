using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class SquareFriendshipRootsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/jaharialikhani2015generalizedfriendship");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The square friendship graphs have an exact domination polynomial, only the real root zero for odd petal counts, and an explicit bound on every complex root.",
        H("Domination roots of square friendship graphs"),
        Blocks(
            Node("vertices", "Vertex", "Vertices of the square flower", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "For n petals, the vertices are Option (Fin n × Fin 3), with none representing the common hub. Each petal contributes three distinct non-hub vertices."),
            Node("square-friendship", "squareFriendship", "The common-vertex square graph", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "Section 2 and Figure 2 of arXiv:1501.05856v1 specify n copies of the four-cycle meeting at one vertex. In each petal i the edges in cyclic order are hub–(i,0)–(i,1)–(i,2)–hub. The adjacency is symmetric and loopless, and distinct petals have no edge between their non-hub vertices."),
            Node("dominates", "Dominates", "Closed-neighborhood domination", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "A finite vertex subset dominates if every vertex equals a selected vertex or is adjacent to a selected vertex."),
            Node("dominating-sets", "dominatingSets", "Family of dominating subsets", DescribeRole.Definition,
                AssessedProvenance.FromRepo(Source),
                "Filter the finite family of all vertex subsets by closed-neighborhood domination."),
            Node("domination-polynomial", "dominationPolynomial", "Ordinary domination polynomial", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Source),
                "For a finite simple graph and a commutative coefficient ring, sum X raised to the cardinality of S over all vertex subsets S meeting every closed neighborhood. The finite family is dominatingSets of the graph."),
            Node("quadratic", "A", "Local quadratic factor", DescribeRole.Definition,
                AssessedProvenance.FromRepo(Source),
                "Over a commutative ring the quadratic A(x) is x² + 3x + 3."),
            Node("closed-form", "squareFriendship_polynomial", "Exact weighted enumeration", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Source),
                "For every natural n and every commutative coefficient ring, the domination polynomial is Xⁿ[X A(X)ⁿ + (A(X) − 2)ⁿ − 1]. A subset is determined by its hub bit and its restrictions to the petals. When the hub is selected, the allowable restriction on each petal is any nonempty subset, of weight X A(X). When the hub is omitted, the local path requires its middle vertex or both endpoints, of weight X(A(X) − 2). The one product choice using only middle vertices leaves the hub undominated and contributes the subtracted Xⁿ. Theorem 4 of the source gives a recurrence for the same polynomial. At n = 0 the isolated hub gives X."),
            Node("dominating-set-count", "squareFriendship_dominationCount", "Total number of dominating subsets",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "For every natural n the finite family dominatingSets has cardinality 7ⁿ + 5ⁿ − 1. The hub-selected product has seven choices per petal and the hub-omitted product has five, with its all-middle choice excluded."),
            Node("odd-real-roots", "odd_real_root_iff_zero", "Conjecture 1 for every odd petal count",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "For every odd natural n and every real x, evaluating the graph's domination polynomial gives zero exactly when x = 0. The quadratic A is strictly positive. For x ≤ −1 the odd power of A(x) − 2 is strictly less than the odd power of A(x). For −1 < x < 0 it is less than 1. In both cases the bracket in the closed form is strictly negative. For positive x the bracket is strictly positive. Odd n is positive, so Xⁿ gives the zero at x = 0."),
            Node("uniform-complex-bound", "complex_root_modulus_bound", "Uniform finite bound for Question 2",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "For every natural n, complex root z, and real t > 0, its modulus r is at most max{8, 1 + exp(t), (3 + sqrt(21 + 8n/t))/2}. At a nonzero root with A(z) nonzero, division by A(z)ⁿ first gives r ≤ exp(2n/|A(z)|) + |A(z)|⁻ⁿ. When r ≥ 8 the quadratic triangle inequality gives |A(z)| ≥ r² − 3r − 3 ≥ 1, yielding (r² − 3r − 3) log(r − 1) ≤ 2n. Comparing the two terms controlled by t proves the uniform bound. The source note gives the sharp asymptotic for the largest modulus in a separate analytic proof, with the matching root supplied by Rouché's theorem."))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role,
        AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))), role);
}
