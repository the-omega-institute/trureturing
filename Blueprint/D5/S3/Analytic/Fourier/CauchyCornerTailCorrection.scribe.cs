using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A quadratic error bound for the first relative correction of a distant Cauchy tail.",
        H("Distant-input Cauchy tail"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-far-tail-correction"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerTailCorrection.cauchy_corner_far_tail_correction"),
            H("Full trace norm through the first relative correction"),
            StatementSource.FromAuthor(Disp(Bound())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The norm is the full sum of singular values.")),
                Paragraph(Text(
                    "Write z = u + ia. On the rectangle, approximate "
                    + "the kernel i/(v + z) by i/v − iz/v². The residual R satisfies "
                    + "R + zR/v = iz²/v³, with all kernels extended by zero. The supported "
                    + "multipliers on the output and input have operator norms with product "
                    + "at most τ. The trace ideal inequality therefore absorbs the residual "
                    + "term. The rank-one kernel iz²/v³ contributes at most √(m/N)τ²/√5 "
                    + "since the integral of v⁻⁶ is 1/(5N⁵). With τ at most one half, the "
                    + "residual divided by √(m/N) is bounded by τ².")),
                Paragraph(Text(
                    "For the rank-two approximation use the constant and iu output rows "
                    + "on (0, m). The input moments of v⁻², v⁻³ and v⁻⁴ are 1/N, "
                    + "1/(2N²) and 1/(3N³). With r = m/N and b = a/N, the centered "
                    + "Gram trace is r(1 − r/2 + r²/9 + b²/3) and its determinant is r⁴/144. "
                    + "The squared normalized trace norm is 1 − r/3 + r²/9 + b²/3. "
                    + "Subtracting (1 − r/6)² leaves r²/12 + b²/3. The sum of the two "
                    + "nonnegative values before squaring is at least one, so the normalized "
                    + "rank-two discrepancy is at most τ²/3.")),
                Paragraph(Text(
                    "The identity in `CauchyCornerRectangle.cauchy_corner_half_line_convergence` "
                    + "identifies this tail integral operator with the positive half-line operator "
                    + "minus its input truncation at N. Equality of the integral operators "
                    + "gives equality in the trace class subtype, since witness proofs are irrelevant.")),
                Paragraph(Text(
                    "The closed-form expansion is developed in "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7651954674 "
                    + "and the formalization request is recorded at "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7651970365"))),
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
        var u = F.Id("u");
        var v = F.Id("v");
        var kernel = F.Id("K");
        var h = F.Id("h");
        var op = F.Id("T");
        var t = F.Id("t");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var let = Seq(Operatorname, Grp(F.Id("let")), Sp);
        var nextRow = Seq(RowBreak, Grp());
        var support = Seq(Open, D(0), Comma, Sp, m, Close, Sp, Times, Sp,
            Open, cutoff, Comma, Sp, Infty, Close);
        var indicator = new Formula.Subscript(Seq(Mathbf, Grp(D(1))), support);
        var kernelValue = new Formula.Fraction(Seq(indicator, Open, u, Comma, Sp, v, Close),
            Seq(a, Minus, F.Id("i"), Open, u, Plus, v, Close));
        var space = Seq(Square(F.Id("L")), Open, reals, Comma, Sp, Mu, Comma, Sp,
            Mathbb, Grp(F.Id("C")), Close);
        var energy = Seq(Square(a), Plus, Square(m));
        var numerator = Multiply(new Formula.Fraction(D(4), D(3)), Seq(Open, energy, Close));
        var correction = Seq(Open, D(1), Minus,
            new Formula.Fraction(m, Multiply(D(6), cutoff)), Close);
        return Seq(
            Begin, Grp(F.Id("gathered")),
            let, Mu, Colon, Eq, F.Text, Grp(F.Id("Lebesgue"), Sp, F.Id("measure"), Sp, F.Id("on"), Sp),
            reals, Comma, nextRow,
            Forall, Sp, a, Comma, Sp, m, Comma, Sp, cutoff, Colon, reals, Comma, nextRow,
            let, Tau, Colon, Eq, new Formula.Fraction(Root(energy), cutoff), Comma, nextRow,
            Open, D(0), Lt, a, Sp, Land, Sp, D(0), Lt, m, Sp, Land, Sp, D(0), Lt, cutoff,
            Sp, Land, Sp, Tau, Le, new Formula.Fraction(D(1), D(2)), Close, Implies, nextRow,
            let, Call("K", u, v), Colon, Eq, kernelValue, Comma, nextRow,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Sp, Times, Sp, Mu)), Comma, nextRow,
            let, op, Colon, Eq, Call("integralKernelOp", Mu, kernel, h),
            F.Text, Grp(Sp, F.Id("on"), Sp), space, Comma, nextRow,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, nextRow,
            Bar, new Formula.Fraction(Call("traceNorm", op, t), Root(new Formula.Fraction(m, cutoff))),
            Minus, correction, Bar, Le, new Formula.Fraction(numerator, Square(cutoff)),
            End, Grp(F.Id("gathered")));
    }
}
