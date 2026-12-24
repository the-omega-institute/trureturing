using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumContext;

internal sealed class OverlapWeightNormalisationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuantumContext/OverlapWeightNormalisation.";

    private static readonly LibraryNoteRef LogiuratoSmerzi =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/logiuratosmerzi2012noncontextual");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weight normalised on every probability tuple of length at least three and bounded on one side of an interval is affine.",
        H("Normalised overlap weights are affine"),
        Blocks(
            Paragraph(Text(
                "A unit vector and an orthonormal basis of n vectors give n squared overlaps. They are nonnegative and add up to 1. "
                + "Suppose each outcome receives a weight G(t) that depends only on its squared overlap t, and the n weights always add up to 1. "
                + "The theorem determines G on the interval from 0 to 1 when n is at least 3. "
                + "Throughout, G is a function from the real numbers to the real numbers, and only its values on that interval matter.")),
            Define("overlap-weight-normalised", "IsNormalised", "Normalised weights",
                Logic(Normalised(X("n")), FormulaLogicOperator.Iff, Tuples()),
                "The tuple t runs over all lists of n nonnegative real numbers with sum 1."),
            Define("overlap-weight-one-sided-bound", "OneSidedBoundedSomewhere", "A one-sided bound on one interval",
                Logic(Bounded, FormulaLogicOperator.Iff, BoundBody()),
                "One interval is enough, and either a lower or an upper bound is allowed. A nonnegative weight satisfies this condition, and so does a "
                + "weight that is continuous on the interval from 0 to 1."),
            Describe.Lean(
                DescribeId.Create("normalised-overlap-weight-affine"),
                DeclarationHandle.Create(Prefix + "normalised_overlap_weight_affine"),
                H("Normalisation over three or more outcomes forces an affine weight"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(LogiuratoSmerzi),
                Blocks(
                    Paragraph(Text(
                        "The first clause needs no bound on G. An affine weight whose slope is 1 - n G(0) is normalised, and for n at least 2 it is nonnegative "
                        + "exactly when G(0) lies between 0 and 1/(n - 1). The second clause is the converse. If G is bounded on one side of some interval, then for n at least 3 "
                        + "every normalised weight has this form. If the same G is normalised for two different numbers of outcomes, "
                        + "the larger being at least 3, then G(0) = 0 and G(t) = t. For squared overlaps this is the Born weight.")),
                    Paragraph(Text(
                        "Proof. Compare the tuples (s, t, 1 - s - t, 0, ..., 0) and (s + t, 0, 1 - s - t, 0, ..., 0). "
                        + "This gives G(s) + G(t) = G(s + t) + G(0), and the tuple (1, 0, ..., 0) gives G(1) = 1 - (n - 1) G(0). "
                        + "Let B(x) = G(x) - G(0) - (1 - n G(0)) x. Then B(1) = 0 and B(s + t) = B(s) + B(t) whenever s and t are nonnegative with sum at most 1. "
                        + "Hence B vanishes at every rational point of the interval from 0 to 1, and B does not change under a rational translation that stays in it. "
                        + "Every point can be moved into the given interval by such a translation, so a lower bound there holds everywhere. "
                        + "Because B(x) + B(1 - x) = 0, a lower bound is also an upper bound. "
                        + "The frozen theorem bounded_interval_stability, used with defect zero, then gives B = 0. "
                        + "For an upper bound apply the argument to -B. For two sizes n and m the tuple (1, 0, ..., 0) gives (m - n) G(0) = 0.")),
                    Paragraph(Text(
                        "The restriction to n at least 3 is needed. For n = 2 the weight 3t² - 2t³ is normalised and not affine, and at (1/3, 1/3, 1/3) it adds up to 7/9. "
                        + "Some bound is needed as well. An additive function on the real numbers that takes the value 1 at 1 and is not linear exists by the axiom of choice, "
                        + "and it is normalised for every n. These two examples are hand calculations and are not Lean theorems.")),
                    Paragraph(Text(
                        "Logiurato and Smerzi compare three outcomes with two and deduce linearity for a probability, which is nonnegative and vanishes at coefficient 0. "
                        + "They derive its continuity. The constant term, the bound on one side of a single interval and the statement for two sizes are not taken "
                        + "from their article. That an additive function bounded on one side of an interval is linear is classical for Cauchy's equation. "
                        + "No novelty is claimed."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Define(string id, string declaration, string title, Formula formula, string text) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);

    private static Formula X(string name) => F.Id(name);
    private static Formula Nat => Seq(Mathbb, Grp(X("N")));
    private static Formula Real => Seq(Mathbb, Grp(X("R")));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(X(name))), [.. args]);
    private static Formula G(Formula x) => new Formula.Apply(X("G"), [x]);
    private static Formula Par(Formula body) => Seq(Open, body, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) => new Formula.Logic(Par(a), op, Par(b));
    private static Formula Implies(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Equal(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula AtMost(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Less(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThan, b);
    private static Formula Unit => Seq(OpenBracket, D(0), Comma, Sp, D(1), CloseBracket);
    private static Formula Normalised(Formula n) => Call("IsNormalised", n, X("G"));
    private static Formula Bounded => Call("OneSidedBoundedSomewhere", X("G"));
    private static Formula SumOver(Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(X("i"), InMacro, Sp, Call("Fin", X("n")))), Sp, body);

    private static Formula Tuples()
    {
        Formula entry = new Formula.Apply(X("t"), [X("i")]);
        return All("t", new Formula.TypeArrow(Call("Fin", X("n")), Real), Implies(
            All("i", Call("Fin", X("n")), AtMost(D(0), entry)),
            Implies(Equal(SumOver(entry), D(1)), Equal(SumOver(G(entry)), D(1)))));
    }

    private static Formula BoundBody()
    {
        Formula interval = Seq(Open, F.Alpha, Comma, Sp, F.Beta, Close);
        return Seq(Exists, Sp, F.Alpha, Comma, F.Beta, Comma, X("M"), InMacro, Sp, Real, Comma, Sp,
            D(0), Le, Sp, F.Alpha, Sp, Land, Sp, F.Alpha, Lt, Sp, F.Beta, Sp, Land, Sp, F.Beta, Le, Sp, D(1), Sp, Land, Sp,
            Par(Logic(All("t", interval, AtMost(X("M"), G(X("t")))), FormulaLogicOperator.Or,
                All("t", interval, AtMost(G(X("t")), X("M"))))));
    }

    private static Formula Affine() => All("t", Unit, Equal(G(X("t")),
        Seq(G(D(0)), Plus, Par(Seq(D(1), Minus, X("n"), Sp, G(D(0)))), Sp, X("t"))));

    private static Formula Statement()
    {
        Formula sign = Logic(All("t", Unit, AtMost(D(0), G(X("t")))), FormulaLogicOperator.Iff,
            Seq(D(0), Le, Sp, G(D(0)), Sp, Land, Sp,
                AtMost(G(D(0)), new Formula.Fraction(D(1), Seq(X("n"), Minus, D(1))))));
        return new Formula.Aligned([
            Seq(Forall, Sp, X("G"), Colon, new Formula.TypeArrow(Real, Real), Comma),
            Seq(Open, Forall, Sp, X("n"), InMacro, Sp, Nat, Comma, Sp, Par(Affine()), Sp, Rightarrow),
            Seq(Quad, Sp, Normalised(X("n")), Sp, Land, Sp, Par(Implies(AtMost(D(2), X("n")), sign)), Close),
            Seq(Land, Sp, Open, Bounded, Sp, Rightarrow),
            Seq(Quad, Sp, Open, Forall, Sp, X("n"), InMacro, Sp, Nat, Comma, Sp, AtMost(D(3), X("n")), Sp, Rightarrow, Sp,
                Par(Logic(Normalised(X("n")), FormulaLogicOperator.Iff, Affine())), Close),
            Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, X("n"), Comma, X("m"), InMacro, Sp, Nat, Comma, Sp,
                Par(Seq(AtMost(D(1), X("n")), Sp, Land, Sp, Less(X("n"), X("m")), Sp, Land, Sp, AtMost(D(3), X("m")),
                    Sp, Land, Sp, Normalised(X("n")), Sp, Land, Sp, Normalised(X("m")))), Sp, Rightarrow),
            Seq(Quad, Quad, Sp, All("t", Unit, Equal(G(X("t")), X("t"))), Close, Close),
        ]);
    }
}
