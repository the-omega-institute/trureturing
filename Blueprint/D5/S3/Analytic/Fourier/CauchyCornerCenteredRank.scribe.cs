using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerCenteredRankDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite-rank approximation bound for the zero-extended Cauchy tail in full trace norm.",
        H("Centered approximation of the Cauchy tail"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-centered-rank-approximation"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerCenteredRank.cauchy_corner_centered_rank_approximation"),
            H("Cardinal rank and full trace-norm error"),
            StatementSource.FromAuthor(Disp(Bound())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Work on complex Lebesgue L² of the real line. The kernel K is "
                    + "1/(a − i(u + v)) on (0, m) × (N, ∞) and zero elsewhere. "
                    + "The half-line convergence theorem in CauchyCornerRectangle identifies "
                    + "the corresponding trace-class operator D with the half-line operator "
                    + "minus its input truncation at N.")),
                Paragraph(Text(
                    "Write x = u − m/2 and z = v + m/2 + ia on the support. Sum the first k "
                    + "separated terms i(−x)ʲ z⁻ʲ⁻¹, extending each factor by zero. Each term "
                    + "has rank at most one, so their sum Q has cardinal rank at most k. "
                    + "The residual kernel R satisfies R + xR/z = i(−x)ᵏ z⁻ᵏ⁻¹. "
                    + "The product of the two supported multiplier norms is at most q.")),
                Paragraph(Text(
                    "The output moment is m(m/2)²ᵏ/(2k + 1). The inverse-square input "
                    + "integral is arctan(a/S)/a, and |z| is bounded below by "
                    + "√(a² + S²). The rank-one norm formula and trace ideal inequality "
                    + "give the bound for the full trace norm of D − Q, including k = 0. "
                    + "The bound is an upper bound on the best error at rank at most k.")),
                Paragraph(Text(
                    "[Reviewed proof](https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7662195562) "
                    + "and [formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7662200144)."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Root(Formula x) => Seq(Sqrt, Grp(x));

    private static Formula Square(Formula x) => new Formula.Power(x, D(2));

    private static Formula Bound()
    {
        var a = F.Id("a");
        var m = F.Id("m");
        var cutoff = F.Id("N");
        var s = F.Id("S");
        var q = F.Id("q");
        var k = F.Id("k");
        var kernel = F.Id("K");
        var h = F.Id("h");
        var t = F.Id("t");
        var op = F.Id("D");
        var approximation = F.Id("Q");
        var amplitude = F.Id("H");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var let = Seq(Operatorname, Grp(F.Id("let")), Sp);
        var nextRow = Seq(RowBreak, Grp());
        var ratio = new Formula.Fraction(m, Multiply(D(2), Root(Seq(Square(a), Plus, Square(s)))));
        var angle = Call("arctan", new Formula.Fraction(a, s));
        var sqrtMoment = Root(Seq(Multiply(D(2), k), Plus, D(1)));
        var denominator = Multiply(sqrtMoment, Seq(Open, D(1), Minus, q, Close));
        var error = new Formula.Fraction(Multiply(amplitude, new Formula.Power(q, k)), denominator);
        var traceError = new Formula.Subscript(new Formula.Norm(Seq(op, Minus, approximation)), D(1));
        return Seq(
            Begin, Grp(F.Id("gathered")),
            Forall, Sp, a, Comma, Sp, m, Comma, Sp, cutoff, Colon, reals, Comma, Sp,
            Forall, Sp, k, Colon, naturals, Comma, nextRow,
            Open, D(0), Lt, a, Sp, Land, Sp, D(0), Lt, m, Sp, Land, Sp, D(0), Lt, cutoff, Close, Implies, nextRow,
            let, s, Eq, cutoff, Plus, new Formula.Fraction(m, D(2)), Comma, Sp,
            q, Eq, ratio, Comma, Sp, amplitude, Eq, Root(Multiply(new Formula.Fraction(m, a), angle)), Comma, nextRow,
            let, kernel, Eq, Call("tailKernel", a, m, Call("Ioi", cutoff)), Comma, nextRow,
            q, Lt, D(1), Sp, Land, Sp, Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Times, Mu)), Comma, nextRow,
            let, op, Eq, Call("integralKernelOp", Mu, kernel, h), Comma, nextRow,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, Sp,
            Exists, Sp, approximation, Colon, Call("TraceClass", Seq(Square(F.Id("L")), Open, reals, Comma, Mu, Comma,
                Mathbb, Grp(F.Id("C")), Close)), Comma, nextRow,
            Call("rank", approximation), Le, Sp, k, Sp, Land, Sp, traceError, Le, error,
            End, Grp(F.Id("gathered")));
    }
}
