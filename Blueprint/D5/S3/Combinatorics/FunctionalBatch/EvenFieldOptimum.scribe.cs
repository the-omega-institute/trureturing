using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FunctionalBatch;

internal sealed class FunctionalBatchEvenFieldOptimumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.";
    private static readonly LibraryNoteRef Problem =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/kilicravagnanisalizzoni2025functionalbatch");
    private static readonly LibraryNoteRef Construction =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/essayagzabokritskiy2026functionalbatch");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The remaining even-field range of Kılıç–Ravagnani–Salizzoni Problem 3.13",
        H("Optimal Functional Batch Length in the Remaining Even-Field Range"), Blocks(
            Describe.Lean(DescribeId.Create("admissible-length"),
                DeclarationHandle.Create(Prefix + "admissibleLength"),
                H("Functional batch length"), StatementSource.FromAuthor(Disp(Admissible())),
                AssessedProvenance.FromLiterature(Problem), Blocks(
                    Paragraph(Text("A generator is a matrix with s rows and n columns and rank s. The predicate Serves quantifies over all functions from Fin t to K^s with nonzero values. The predicate Recovers checks pairwise disjointness and span membership at each request index. One matrix serves every ordered list of t nonzero requests in the column space K^s. For each list there are pairwise disjoint finite sets of column indices whose corresponding linear spans contain the requests. Requests and column values can repeat, and the recovery sets may have arbitrary sizes."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("doubled-projective-upper"),
                DeclarationHandle.Create(Prefix + "doubled_projective_upper"),
                H("Two tagged copies of the projective points serve every list"), StatementSource.FromAuthor(Disp(Upper())),
                AssessedProvenance.FromRepo(Construction), Blocks(
                    Paragraph(Text("Fix any nonzero vector on each projective point. Use it at both tagged indices for the point. The resulting 2N columns span K^s. A nonzero demand coefficient produces a determinant permutation and a direction for each selected entry. A translate witness places the direction in the span of the real row and column endpoints. Each real row index and each real column index occurs at most once. Zero endpoints contribute no index. Matching fibers of the demanded and selected directions assigns recoveries of size one or two to the original request list."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unrestricted-lower-bound"),
                DeclarationHandle.Create(Prefix + "length_mul_bound"),
                H("Repeated requests force the unrestricted lower bound"), StatementSource.FromAuthor(Disp(Lower())),
                AssessedProvenance.FromLiterature(Construction), Blocks(
                    Paragraph(Text("The carrier C and the projectivization of V are finite. Put N equal to the projective point count. For t repeats of direction p, every recovery is nonempty. If a are singletons, their disjointness gives 2t − a at most n. Each singleton uses a different nonzero column in direction p. Summing the resulting bounds over projective directions counts each nonzero column once and gives 2tN at most (N + 1)n. At t = N + 1 this forces n to be at least 2N. The argument allows zero columns, repeated column values and all recovery sizes. Compare Essayag and Zabokritskiy, Lemma 2.5."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("even-field-optimum"),
                DeclarationHandle.Create(Prefix + "projectiveBatch_isLeast_quotient"),
                H("Least length in positive dimensions over even fields"), StatementSource.FromAuthor(Disp(Optimum())),
                AssessedProvenance.FromRepo(Problem), Blocks(
                    Paragraph(Text("For every finite field of order q = 2^ℓ with ℓ at least two and dimension s at least one, put N = (q^s − 1)/(q − 1). The quotient is in the natural numbers and divides exactly. The least length at t = N + 1 is 2N in the model of Kılıç, Ravagnani and Salizzoni. The rank condition follows from the span of the fixed doubled columns. The minimum uses the unrestricted service predicate and the lower bound for all column families.")),
                    Paragraph(Text("The published binary result is equation (6) in Kılıç, Ravagnani and Salizzoni, attributed to Yohananov and Yaakobi and independently to Hollmann, Khathuria, Riet and Skachek. In dimension one, two singleton columns attain the bound. Their Theorem 3.1 gives the dimension-two equality. Essayag and Zabokritskiy give the odd-order result in Theorem 2.3 and Corollary 1.2(b), and identify the remaining even-field range in Section 5. At q = 4 and s = 3 the formula gives 22 requests and 42 columns."))),
                DescribeRole.Theorem))));

    private static Formula X(string name) => F.Id(name);
    private static Formula N(int value) => new Formula.Number(value);
    private static Formula App(string name, params Formula[] args) => Call(name, args);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Ne(Formula a, Formula b) => new Formula.Not(Eq(a, b));
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Add(Formula a, Formula b) => Seq(a, Plus, b);
    private static Formula Times(Formula a, Formula b) => Seq(a, Sp, Cdot, Sp, b);
    private static Formula Diff(Formula a, Formula b) => Seq(a, Minus, b);
    private static Formula Pow(Formula a, Formula b) => new Formula.Power(a, b);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Nat => X("Nat");
    private static Formula P(Formula a) => Seq(Open, a, Close);

    private static Formula Fin(Formula n) => App("Fin", n);
    private static Formula V => Arrow(Fin(X("s")), X("K"));
    private static Formula Point(Formula v) => App("Projectivization", X("K"), v);
    private static Formula Recovery(Formula g, Formula r, Formula sets) => App("Recovers", X("K"), g, r, sets);
    private static Formula Admissible()
    {
        var k = X("K");
        var s = X("s");
        var t = X("t");
        var n = X("n");
        var matrix = App("Matrix", Fin(s), Fin(n), k);
        var generator = And(Eq(App("rank", X("G")), s), App("Serves", k, App("col", X("G")), t));
        var definition = Eq(App("admissibleLength", k, s, t, n), Ex("G", matrix, generator));
        return All("K", X("Field"), All("s", Nat, All("t", Nat, All("n", Nat, definition))));
    }

    private static Formula Lower()
    {
        var v = X("V");
        var c = X("C");
        var g = X("g");
        var size = App("card", Point(v));
        var t = X("t");
        var length = App("card", c);
        var bound = Le(Times(size, Times(N(2), t)), Times(P(Add(size, N(1))), length));
        var instances = Seq(OpenBracket, App("Fintype", Point(v)), CloseBracket, Sp,
            All("g", Arrow(c, v), All("t", Nat, Imp(App("Serves", X("K"), g, t), bound))));
        return All("K", X("Field"), All("V", App("VectorSpace", X("K")),
            All("C", X("FiniteType"), instances)));
    }

    private static Formula Upper()
    {
        var point = Point(V);
        var physical = Seq(Fin(N(2)), F.Times, point);
        var u = X("u");
        var g = App("doubledColumns", u);
        var r = X("r");
        var sets = X("R");
        var i = X("i");
        var size = App("projectiveCount", Pow(N(2), X("ell")), X("s"));
        var t = Fin(Add(size, N(1)));
        var eachSize = App("card", App("R", i));
        var ranges = All("i", t, And(Le(N(1), eachSize), Le(eachSize, N(2))));
        var recovers = All("r", Arrow(t, V), Imp(All("i", t, Ne(App("r", i), N(0))),
            Ex("R", Arrow(t, App("Finset", physical)), And(ranges, Recovery(g, r, sets)))));
        return FieldRange(N(1), All("u", Arrow(point, V),
            Imp(All("p", point, Eq(App("projectiveOrbit", App("u", X("p"))), App("some", X("p")))),
                And(Eq(App("card", physical), Times(N(2), size)),
                    And(Eq(App("span", X("K"), App("range", g)), X("Top")), recovers)))));
    }

    private static Formula Optimum()
    {
        var q = Pow(N(2), X("ell"));
        var size = new Formula.Fraction(Diff(Pow(P(q), X("s")), N(1)), Diff(q, N(1)));
        var lengths = Seq(OpenBrace, X("n"), Mid, App("admissibleLength", X("K"), X("s"),
            Add(size, N(1)), X("n")), CloseBrace);
        return FieldRange(N(1), App("IsLeast", lengths, Times(N(2), size)));
    }

    private static Formula FieldRange(Formula minimumDimension, Formula body) =>
        All("K", X("FiniteField"), All("ell", Nat, All("s", Nat,
            Imp(Le(N(2), X("ell")), Imp(Le(minimumDimension, X("s")),
                Imp(Eq(App("card", X("K")), Pow(N(2), X("ell"))), body))))));

}
