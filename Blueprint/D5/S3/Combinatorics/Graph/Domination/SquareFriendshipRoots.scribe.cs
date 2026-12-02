using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class SquareFriendshipRootsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Domination/SquareFriendshipRoots.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/jaharialikhani2015generalizedfriendship");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The square friendship graphs have an exact domination polynomial. For odd petal counts it vanishes exactly at zero and is strictly positive at every other real argument. Every complex root satisfies an explicit finite modulus bound.",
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
            Node("odd-real-roots", "odd_real_root_iff_zero", "Strict positivity and the exact zero for odd petal counts",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "Write Dₙ for the actual graph's domination polynomial. The quadratic A is strictly positive. For x ≤ −1 the odd power of A(x) − 2 is strictly less than the odd power of A(x). For −1 < x < 0 it is less than 1. In both cases the bracket and the factor xⁿ are strictly negative, so their product is positive. For x > 0 both factors are positive. Odd n is positive, so the factor Xⁿ gives the zero at x = 0. The zero characterization proves Conjecture 1 of Jahari and Alikhani.",
                OddEvaluation()),
            Node("uniform-complex-bound", "complex_root_modulus_bound", "Uniform finite bound for Question 2",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "Write Dₙ for the actual graph's domination polynomial. The bound holds for every natural n, including the isolated hub at n = 0, and for every complex root z and real t > 0. At modulus r ≥ 4, the quadratic triangle inequality and (r − 4)(r + 1) ≥ 0 give |A(z)| ≥ r² − 3r − 3 ≥ 1, so both z and A(z) are nonzero. Dividing by A(z)ⁿ gives r ≤ exp(2n/|A(z)|) + |A(z)|⁻ⁿ and hence (r² − 3r − 3) log(r − 1) ≤ 2n. If r exceeds 1 + exp(t), then log(r − 1) exceeds t. The resulting quadratic inequality gives the square-root term. The source note gives the sharp asymptotic for the largest modulus in a separate analytic proof, with the matching root supplied by Rouché's theorem.",
                ComplexBound()))));

    private static DocumentBlock Node(string id, string name, string title, DescribeRole role,
        AssessedProvenance provenance, string prose, Formula? formula = null) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
            provenance, Blocks(Paragraph(Text(prose))), role);

    private static Formula Parenthesize(Formula formula) => Seq(Open, formula, Close);
    private static Formula Domain(string name) => Seq(Mathbb, Grp(FormulaDsl.Id(name)));
    private static Formula All(Formula variable, string domain, Formula body) =>
        Seq(Forall, Sp, Parenthesize(Seq(variable, Colon, Domain(domain))), Comma, Sp, body);
    private static Formula Eval(Formula n, Formula argument) =>
        new Formula.Apply(new Formula.Subscript(FormulaDsl.Id("D"), n), [argument]);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula OddEvaluation()
    {
        var n = FormulaDsl.Id("n");
        var x = FormulaDsl.Id("x");
        var zero = new Formula.Logic(Equal(Eval(n, x), D(0)), FormulaLogicOperator.Iff, Equal(x, D(0)));
        var nonzero = new Formula.Relation(x, FormulaRelationOperator.NotEqual, D(0));
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, Eval(n, x));
        var conclusion = new Formula.Logic(Parenthesize(zero), FormulaLogicOperator.And,
            Parenthesize(Implies(nonzero, positive)));
        var odd = new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id("Odd"))), [n]);
        return All(n, "N", All(x, "R", Implies(odd, conclusion)));
    }

    private static Formula ComplexBound()
    {
        var n = FormulaDsl.Id("n");
        var z = FormulaDsl.Id("z");
        var t = FormulaDsl.Id("t");
        var radicand = Seq(D(2, 1), Plus, new Formula.Fraction(Seq(D(8), n), t));
        var quadraticBound = new Formula.Fraction(Seq(D(3), Plus, Seq(Sqrt, Grp(radicand))), D(2));
        var exponentialBound = Seq(D(1), Plus, new Formula.Apply(Exp, [t]));
        var bound = new Formula.Apply(Max, [D(4), exponentialBound, quadraticBound]);
        var inequality = new Formula.Relation(Seq(FormulaDsl.Bar, z, FormulaDsl.Bar),
            FormulaRelationOperator.LessThanOrEqual, bound);
        var positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, t);
        return All(n, "N", All(z, "C", All(t, "R",
            Implies(Equal(Eval(n, z), D(0)), Implies(positive, inequality)))));
    }
}
