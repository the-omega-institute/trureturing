using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailPhaseDocument : IScribeDocumentDefinition
{
    private const string Declaration =
        "D5/S3/Analytic/Fourier/CauchyCornerTailPhase.cauchy_corner_tail_phase_range";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact cyclic phase range on the physical half-line Cauchy support.",
        H("Open phase range of the physical Cauchy cycle"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-tail-phase-range"),
            DeclarationHandle.Create(Declaration),
            H("Sharp range in every cycle degree at least two"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The coordinates of p are the output tuple u and the input tuple v. "
                    + "The permutation finRotate(k, i) adds one modulo k. The symbol real "
                    + "casts the natural floor to the reals.")),
                Paragraph(Text(
                    "On the physical support (0, m) × (N, ∞), take a = b or a = −b. "
                    + "The physical reciprocal (a − i(u + v))⁻¹ equals i times "
                    + "Kₐ(u, v) = (u + v + ia)⁻¹. In the alternating cyclic product, "
                    + "the i from each factor cancels the −i from its conjugated partner. "
                    + "Since u + v is positive, the argument of Kₐ(u, v) is "
                    + "−sgn(a) arctan(b/(u + v)). The product therefore has positive "
                    + "modulus and its factor arguments sum to −sgn(a) times the displayed "
                    + "scalar. The displayed sum is exactly the source's Θ after shifting "
                    + "its one-based cyclic indexing to Fin(k). Setting the upper input "
                    + "endpoint to infinity makes both upper-end arctangent terms in the "
                    + "source radius vanish. The source's half-line phase-range assertion "
                    + "then gives precisely the displayed equivalence. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7671081596")),
                Paragraph(Text(
                    "At input N the reference edge differences telescope. Their positive "
                    + "and negative variations have the same total T. Each variation "
                    + "has magnitude at most R, the difference of the two output-endpoint "
                    + "arctangents at N. The disjoint sign classes imply that the smaller "
                    + "class has at most floor(k/2) edges, so T is at most floor(k/2) R. "
                    + "The arctangent subtraction formula makes the denominator strictly "
                    + "increase with input on an ascending edge. Reversing an edge reverses "
                    + "its difference, and tied edges give zero. Thus each nonzero physical "
                    + "edge lies strictly between zero and its reference value. A nonzero "
                    + "edge makes both sum bounds strict, and an all-zero sum is interior.")),
                Paragraph(Text(
                    "For attainment, alternate x = (m/2)t(1−t) and y = m−x. Put input "
                    + "N/t on each nonwrapping even edge and N/(1−t) on the rest. Subtract "
                    + "the telescoping contribution with constant input N/(1−t). The "
                    + "remaining edges are indexed by j ↦ 2j for 0 ≤ j < floor(k/2), "
                    + "and each gives the same difference of contributions from x to y. "
                    + "The chart arctan(br/(N+wr)) extends each reciprocal-input "
                    + "arctangent continuously to r = 0 and has positive denominator "
                    + "on the closed path. The phase extends continuously to t = 0 and "
                    + "t = 1 with the two stated endpoints. Each interior value has an "
                    + "intermediate parameter in (0, 1), where both tuples meet the "
                    + "strict physical support conditions.")),
                Paragraph(Text(
                    "The preregistered claim is the half-line case for positive m, N "
                    + "and shift magnitude b, with arbitrary natural k ≥ 2. "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/2052"))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula All(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(F.Id(name), Colon, Sp, domain)), Comma, Sp, body);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Statement()
    {
        var m = F.Id("m");
        var n = F.Id("N");
        var b = F.Id("b");
        var k = F.Id("k");
        var z = F.Id("z");
        var i = F.Id("i");
        var p = F.Id("p");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var indices = Call("Fin", k);
        var tuple = Parenthesized(new Formula.TypeArrow(indices, reals));
        var pair = Seq(tuple, Times, Sp, tuple);
        var output = Seq(p, Underscore, Grp(D(1)));
        var input = Seq(p, Underscore, Grp(D(2)));
        var ui = Seq(output, Parenthesized(i));
        var uj = Seq(output, Parenthesized(Call("finRotate", k, i)));
        var vi = Seq(input, Parenthesized(i));
        Formula Angle(Formula h) => Call("arctan", new Formula.Fraction(b, h));
        var summand = Seq(Angle(Seq(vi, Plus, ui)), Minus, Angle(Seq(vi, Plus, uj)));
        var phase = Seq(Sum, Underscore, Grp(i, Sp, InMacro, Sp, indices),
            Sp, Parenthesized(summand));
        var supportU = All("i", indices, Seq(D(0), Lt, Sp, ui, Lt, Sp, m));
        var supportV = All("i", indices, Seq(n, Lt, Sp, vi));
        var exists = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("p"),
            pair, And(Parenthesized(supportU), And(Parenthesized(supportV), Equal(phase, z))));
        var q = Call("real", new Formula.Floor(new Formula.Fraction(k, D(2))));
        var radius = Multiply(q, Parenthesized(Seq(Angle(n), Minus, Angle(Seq(n, Plus, m)))));
        var bounds = Seq(Minus, radius, Lt, Sp, z, Lt, Sp, radius);
        return All("m", reals, All("N", reals, All("k", naturals, All("b", reals,
            Seq(D(0), Lt, Sp, m, Implies, Sp, D(0), Lt, Sp, n, Implies, Sp,
                D(0), Lt, Sp, b, Implies, Sp, D(2), Le, Sp, k, Implies, Sp,
                All("z", reals, new Formula.Logic(Parenthesized(exists),
                    FormulaLogicOperator.Iff, bounds)))))));
    }
}
