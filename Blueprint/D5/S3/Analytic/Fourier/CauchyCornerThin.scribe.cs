using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerThinDocument : IScribeDocumentDefinition
{
    private const string Theorem =
        "D5/S3/Analytic/Fourier/CauchyCornerThin.cauchy_corner_thin_leading";
    private const string Source =
        "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform leading estimate for the full trace norm of a normalized Cauchy corner.",
        H("Leading trace norm of a thin Cauchy corner"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-corner-thin-leading"),
                DeclarationHandle.Create(Theorem),
                H("Uniform absolute and relative errors"),
                StatementSource.FromAuthor(Disp(Estimate())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The operator acts on complex Lebesgue L² on the real line. "
                        + "The Cauchy kernel is 1/(1 − i(x + y)) on (0, r) times the input "
                        + "set J and is zero elsewhere. For a finite input interval (0, s) "
                        + "with r ≤ s the angular factor is arctan(s). For the positive "
                        + "half-line it is π/2. At r = 0 the absolute bound gives trace norm zero.")),
                    Paragraph(Text(
                        "The leading rank-one kernel replaces the row dependence in the denominator "
                        + "by its value at x = 0. The exact resolvent identity expresses the "
                        + "difference by left and right multiplication, with norms bounded by r "
                        + "and 1. Applying the left multiplier to the leading term uses the "
                        + "row second moment r³/3. The trace ideal inequality then gives the "
                        + "absolute error, and division by the positive leading norm gives the "
                        + "relative bound for r > 0.")),
                    Paragraph(Text("See the thin-side law in " + Source))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Estimate()
    {
        var r = F.Id("r");
        var s = F.Id("s");
        var j = F.Id("J");
        var theta = F.Id("q");
        var h = F.Id("h");
        var t = F.Id("t");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernel = Call("tailKernel", D(1), r, j);
        var op = Call("integralKernelOp", Mu, kernel, h);
        var trace = Call("traceNorm", op, t);
        var scale = Seq(Sqrt, Grp(Multiply(r, theta)));
        var denominator = Multiply(Seq(Sqrt, Grp(D(3))), Seq(Open, D(1), Minus, r, Close));
        var finite = Seq(Exists, Sp, s, Colon, reals, Comma, Sp,
            r, Le, Sp, s, Sp, Land, Sp, j, Eq, Call("Ioo", D(0), s), Sp, Land, Sp,
            theta, Eq, Call("arctan", s));
        var half = Seq(j, Eq, Call("Ioi", D(0)), Sp, Land, Sp,
            theta, Eq, new Formula.Fraction(Pi, D(2)));
        var absolute = Seq(Lvert, Sp, trace, Minus, scale, Rvert, Le, Sp,
            new Formula.Fraction(Multiply(scale, r), denominator));
        var relative = Seq(D(0), Lt, Sp, r, Implies, Sp,
            Lvert, Sp, new Formula.Fraction(trace, scale), Minus, D(1), Rvert, Le, Sp,
            new Formula.Fraction(r, denominator));
        return Seq(Forall, Sp, r, Colon, reals, Comma, Sp,
            Forall, Sp, j, Colon, Call("Set", reals), Comma, Sp,
            Forall, Sp, theta, Colon, reals, Comma, Sp,
            D(0), Le, Sp, r, Implies, Sp, r, Lt, Sp, D(1), Implies, Sp,
            Open, Open, finite, Close, Sp, Lor, Sp, Open, half, Close, Close, Implies, Sp,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu)), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, Sp,
            Open, absolute, Sp, Land, Sp, Open, relative, Close, Close);
    }
}
