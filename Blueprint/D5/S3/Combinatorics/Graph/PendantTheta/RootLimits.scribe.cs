using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PendantTheta;

internal sealed class RootLimitsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/PendantTheta/RootLimits";
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Complexes => Seq(Mathbb, Grp(F.Id("C")));
    private static Formula Point => F.Id("z");
    private static Formula Index => F.Id("n");
    private static Formula Variable => F.Id("k");
    private static Formula Indices => F.Id("m");
    private static Formula Roots => F.Id("r");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive-index difference-of-powers roots accumulate exactly on the equimodular locus and at minus one.",
        H("Root limits of the pendant theta evaluation"),
        Blocks(
            Node("root-value", "rootValue", "The complex evaluation",
                Definition(), DescribeRole.Definition,
                "Write P(n, z) for rootValue n z. The evaluation is defined for every natural n and complex z, with both powers in the difference taken at natural exponents."),
            Node("root-mem-locus", "root_mem_locus", "Every positive-index root belongs to the locus",
                RootMembership(), DescribeRole.Theorem,
                "The factors outside the difference account for the roots 0 and −1. The point 0 already satisfies the equimodular equality. At any other root the difference of powers vanishes. Taking moduli gives equal nth powers of two nonnegative real numbers, which are equal because n is positive."),
            Node("limit-mem-locus", "limit_mem_locus", "Limits of positive-index roots",
                LimitMembership(), DescribeRole.Theorem,
                "The equimodular equality defines a closed subset of the complex plane by continuity of both moduli. Its union with the singleton {−1} is closed. Each term is in the union by the positive-index inclusion, so the complex limit lies there as well. The indices only need to be positive at each term."),
            Node("locus-root-sequence", "locus_root_sequence", "A convergent root sequence at every successive index",
                LocusSequence(), DescribeRole.Theorem,
                "The point 0 is approached by the constant zero sequence. At any other point z on the equimodular locus, the quotient w = (1 + z)²/(1 + 2z) is defined, has modulus one and differs from 1. Choose uₖ converging to w with uₖ raised to k + 1 equal to 1. Writing c = z + 1 − w gives c² = w(w − 1), which is nonzero. The principal complex square root of uₖ(uₖ − 1)/c² tends to 1. Adding uₖ − 1 to c times that square root gives r(k), which tends to z and satisfies (1 + r(k))² = uₖ(1 + 2r(k)). Raising this relation to k + 1 shows that P(k + 1, r(k)) vanishes."),
            Node("root-limits-iff", "root_limits_iff", "The full finite root-limit set",
                LimitEquivalence(), DescribeRole.Theorem,
                "Every convergent sequence of roots at strictly increasing positive indices has its limit in the stated union. Conversely, use the indices k + 1 throughout. At −1 take the constant sequence −1. At each point satisfying the equimodular equality, take the sequence furnished for the successive positive indices."))));

    private static DocumentBlock Node(string id, string name, string title,
        Formula statement, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula Definition()
    {
        var shift = Seq(D(1), Plus, Point);
        var doubleShift = Seq(D(1), Plus, D(2), Point);
        return Seq(Forall, Sp, Binder(Index, Naturals), Sp, Binder(Point, Complexes), Comma, Sp,
            Value(Index, Point), Eq, Power(Point, D(2)), Power(Parenthesized(shift), D(2)),
            Parenthesized(Seq(Power(Parenthesized(shift), Seq(D(2), Index)), Minus,
                Power(Parenthesized(doubleShift), Index))));
    }

    private static Formula RootMembership() =>
        Seq(Forall, Sp, Binder(Index, Naturals), Sp, Binder(Point, Complexes), Comma, Sp,
            D(0), Lt, Index, Sp, Rightarrow, Sp, Value(Index, Point), Eq, D(0),
            Sp, Rightarrow, Sp, Locus());

    private static Formula LimitMembership() => new Formula.Aligned([
        Seq(Forall, Sp, Binder(Point, Complexes), Sp, Binder(Indices, SequenceType(Naturals)),
            Sp, Binder(Roots, SequenceType(Complexes)), Comma),
        Seq(PositiveIndices(), Sp, Rightarrow, Sp, RootCondition(Term(Indices)), Sp, Rightarrow,
            Sp, Convergence(), Sp, Rightarrow, Sp, Locus())
    ]);

    private static Formula LocusSequence() =>
        Seq(Forall, Sp, Binder(Point, Complexes), Comma, Sp, Equimodular(), Sp, Rightarrow, Sp,
            Exists, Sp, Binder(Roots, SequenceType(Complexes)), Comma, Sp,
            RootCondition(Seq(Variable, Plus, D(1))), Sp, Land, Sp, Convergence());

    private static Formula LimitEquivalence() => new Formula.Aligned([
        Seq(Forall, Sp, Binder(Point, Complexes), Comma),
        Seq(Open, Exists, Sp, Binder(Indices, SequenceType(Naturals)), Sp,
            Binder(Roots, SequenceType(Complexes)), Comma, Sp, Call("StrictMono", Indices), Sp, Land),
        Seq(PositiveIndices(), Sp, Land, Sp, RootCondition(Term(Indices)), Sp, Land, Sp,
            Convergence(), Close, Sp, Iff, Sp, Locus())
    ]);

    private static Formula Locus() => Seq(Point, Eq, Minus, D(1), Sp, Lor, Sp, Equimodular());

    private static Formula Equimodular() => Seq(
        Power(new Formula.Norm(Seq(D(1), Plus, Point)), D(2)), Eq,
        new Formula.Norm(Seq(D(1), Plus, D(2), Point)));

    private static Formula PositiveIndices() =>
        AtEveryIndex(Seq(D(0), Lt, Term(Indices)));

    private static Formula RootCondition(Formula index) =>
        AtEveryIndex(Seq(Value(index, Term(Roots)), Eq, D(0)));

    private static Formula AtEveryIndex(Formula body) =>
        Parenthesized(Seq(Forall, Sp, Binder(Variable, Naturals), Comma, Sp, body));

    private static Formula Convergence() =>
        Seq(new Formula.Subscript(Lim, Seq(Variable, Sp, To, Sp, Infty)), Sp, Term(Roots), Eq, Point);

    private static Formula SequenceType(Formula range) => Seq(Naturals, Sp, To, Sp, range);
    private static Formula Binder(Formula variable, Formula type) =>
        Parenthesized(Seq(variable, Colon, Sp, type));
    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);
    private static Formula Power(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Term(Formula sequence) => new Formula.Apply(sequence, [Variable]);
    private static Formula Value(Formula index, Formula point) => new Formula.Apply(F.Id("P"), [index, point]);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
