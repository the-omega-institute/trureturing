using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics;

internal sealed class MittagLefflerParameterGrowthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Asymptotics/MittagLefflerParameterGrowth.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AnalyticClosure/chorgedixitkumar2026mittag");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For every fixed complex argument, the Mittag-Leffler function with first parameter two is entire in its second parameter and has order one and infinite exponential type.",
        H("Growth in the second Mittag-Leffler parameter"),
        Blocks(
            Entry("parameter-series", "value", "The parameter series", SeriesStatement(),
                DescribeRole.Definition, AssessedProvenance.FromLiterature(Source),
                "This is equation (1.21) at first parameter two, extended to the whole b-plane using the entire reciprocal Gamma function. The reciprocal takes value zero at each nonpositive integer. The argument z is fixed and may be any complex number."),
            Entry("disk-maximum", "maximum", "The disk supremum", MaximumStatement(),
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source),
                "The supremum ranges over the complex closed disk of real radius r centered at zero. For nonnegative r the disk is nonempty and compact. The theorem proves attainment."),
            Entry("clamped-maximum", "positiveMaximum", "The clamped maximum", ClampedStatement(),
                DescribeRole.Definition, AssessedProvenance.FromRepo(Source),
                "The lower clamp e makes the double logarithm defined for the growth quotient. The clamp has no effect for sufficiently large r."),
            Entry("parameter-growth", "result", "Entireness, order one and infinite type", ResultStatement(),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Source),
                "For each fixed z, differentiability over the complex numbers holds throughout the b-plane. The disk maximum exists for every nonnegative radius. The order is defined by the limsup of the clamped double-log quotient as r tends to positive infinity. The quotient converges to one. The order-one type is the limsup of log M(z,r) divided by r. That quotient diverges to positive infinity.",
                "Write g for reciprocal Gamma. On the strip 1 ≤ Re w ≤ 2, the fixed-strip bound gives C(1+|Im w|)^K exp(π|Im w|/2). The recurrence g(w)=w g(w+1) extends this bound to disks of radius R≥2 with the factor (2R+2)^(R+2). Shifting left from Re w≥1 introduces divisors with modulus at least one. Shifting right from Re w<1 introduces at most R+2 factors, each of modulus at most 2R+2.",
                "Choose an integer L≥max(1,2|z|) and set J=ceil(r)+L and R=r+2J. For |b|≤r and n≥J, two Gamma steps make each successive term at most half the preceding term in norm. The terms through index J are bounded by max(1,|z|)^J times the reciprocal Gamma disk bound. The geometric tail gives local uniform convergence of the entire summands and bounds the disk maximum by (J+2) times this term bound. Its logarithm is O(r log r) for fixed z.",
                "Absolute convergence gives F(z,b)−zF(z,b+2)=g(b). For each integer m≥1, take b=1/2−2m. Then reciprocal Gamma has modulus at least |g(1/2)| m^m/2 by iterating the recurrence. Both b and b+2 lie in the disk of radius 2m. The shift identity therefore gives M(z,2m)≥|g(1/2)| m^m/(2(1+|z|)). Taking m=floor(r/2) yields a positive multiple of r log r as an eventual lower bound for log M(z,r). The bounds squeeze the order quotient and force the type quotient to tend to infinity. The estimates also apply at z=0."))));

    private static DocumentBlock Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] paragraphs) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks(paragraphs.Select(p => Paragraph(Text(p))).ToArray()), role,
            name == "result" ? new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("chorge-dixit-kumar-2026-mittag-leffler-parameter-order"),
                ResolutionKind.Proved) : null);

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula C => Seq(Mathbb, Grp(V("C")));
    private static Formula R => Seq(Mathbb, Grp(V("R")));
    private static Formula Z => V("z");
    private static Formula B => V("b");
    private static Formula Radius => V("r");
    private static Formula N => V("n");
    private static Formula F => Call("F", Z, B);
    private static Formula M => Call("M", Z, Radius);
    private static Formula P => Call("P", Z, Radius);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, V(name), Colon, Sp, type, Comma, Sp, body);
    private static Formula Eq(Formula lhs, Formula rhs) =>
        new Formula.Relation(lhs, FormulaRelationOperator.Equal, rhs);
    private static Formula LeqRel(Formula lhs, Formula rhs) =>
        new Formula.Relation(lhs, FormulaRelationOperator.LessThanOrEqual, rhs);
    private static Formula Add(Formula lhs, Formula rhs) =>
        new Formula.Binary(lhs, FormulaBinaryOperator.Add, rhs);
    private static Formula Abs(Formula arg) => new Formula.Norm(arg);
    private static Formula Limit(Formula body) =>
        Seq(Lim, Underscore, Grp(Seq(Radius, To, Plus, Infty)), Sp, body);
    private static Formula SeriesStatement()
    {
        var shifted = Add(B, Seq(D(2), N));
        var summand = new Formula.Fraction(new Formula.Power(Z, N),
            Seq(Gamma, Open, shifted, Close));
        return All("z", C, All("b", C, Eq(F,
            Seq(Sum, Underscore, Grp(Seq(N, FormulaDsl.Eq, D(0))), Caret, Grp(Infty), Sp, summand))));
    }
    private static Formula MaximumStatement() =>
        All("z", C, All("r", R, Eq(M,
            Seq(Operatorname, Grp(V("sup")), Underscore,
                Grp(Seq(B, InMacro, C, Mid, LeqRel(Abs(B), Radius))), Sp, Abs(F)))));
    private static Formula ClampedStatement() =>
        All("z", C, All("r", R, Eq(P, Call("max", V("e"), M))));
    private static Formula ResultStatement()
    {
        var differentiable = Call("Differentiable", C,
            Seq(Open, B, Sp, Mapsto, Sp, F, Close));
        var attained = All("r", R, Seq(LeqRel(D(0), Radius), Sp, Implies, Sp,
            Exists, Sp, B, Colon, Sp, C, Comma, Sp, LeqRel(Abs(B), Radius),
            Sp, Land, Sp, Eq(Abs(F), M)));
        var order = Eq(Limit(new Formula.Fraction(Call("log", Call("log", P)), Call("log", Radius))), D(1));
        var type = Eq(Limit(new Formula.Fraction(Call("log", M), Radius)), Seq(Plus, Infty));
        return All("z", C, Seq(differentiable, Sp, Land, Sp, Open, attained, Close,
            Sp, Land, Sp, order, Sp, Land, Sp, type));
    }
}
