using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailSecondCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cubic error bound for the second relative correction of a distant Cauchy tail.",
        H("Distant-input Cauchy tail"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-far-tail-second-correction"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerTailSecondCorrection.cauchy_corner_far_tail_second_correction"),
            H("Full trace norm through the second relative correction"),
            StatementSource.FromAuthor(Disp(Bound())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The norm is the full sum of singular values.")),
                Paragraph(Text(
                    "On the supported rectangle write z = u + ia. Subtract the three separated "
                    + "terms i/v − iz/v² + iz²/v³. The residual satisfies R + zR/v = −iz³/v⁴, "
                    + "with the kernels extended by zero. The product of the supported multiplier "
                    + "norms is at most τ. The rank-one right-hand side and the trace ideal "
                    + "inequality give a normalized residual bound τ³/(1 − τ).")),
                Paragraph(Text(
                    "Use the Gram matrices of the original supported polynomial rows and the "
                    + "supported inverse powers. The normalized input moments are the signed "
                    + "unit-interval power moments. In the output variable use u = mt to obtain "
                    + "the exact moments of 1, rt + ib, and (rt + ib)² for r = m/N and b = a/N. "
                    + "Their Gram product has determinant (r³/2160)² and its second elementary "
                    + "invariant has the factor r²/144. The positive square root gives the full "
                    + "trace norm and relates its square to the first two singular-value sums.")),
                Paragraph(Text(
                    "The identity in `CauchyCornerRectangle.cauchy_corner_half_line_convergence` "
                    + "identifies this tail integral operator with the positive half-line operator "
                    + "minus its input truncation at N. Equality of the integral operators "
                    + "gives equality in the trace class subtype, since witness proofs are irrelevant.")),
                Paragraph(Text(
                    "The closed-form expansion is developed in "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7659966329 "
                    + "and the formalization request is recorded at "
                    + "https://github.com/the-omega-institute/trureturing-requests/issues/2005#issuecomment-7659976661"))),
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
        var quadratic = new Formula.Fraction(Seq(new Formula.Fraction(Multiply(D(3), Square(m)),
            D(4, 0)), Minus, new Formula.Fraction(Square(a), D(6))), Square(cutoff));
        var correction = Seq(Open, D(1), Minus,
            new Formula.Fraction(m, Multiply(D(6), cutoff)), Plus, quadratic, Close);
        return Seq(
            Begin, Grp(F.Id("gathered")),
            let, Mu, Colon, Eq, F.Text, Grp(F.Id("Lebesgue"), Sp, F.Id("measure"), Sp, F.Id("on"), Sp),
            reals, Comma, nextRow,
            Forall, Sp, a, Comma, Sp, m, Comma, Sp, cutoff, Colon, reals, Comma, nextRow,
            let, Tau, Colon, Eq, new Formula.Fraction(Root(energy), cutoff), Comma, nextRow,
            Open, D(0), Lt, a, Sp, Land, Sp, D(0), Lt, m, Sp, Land, Sp, D(0), Lt, cutoff,
            Sp, Land, Sp, Tau, Le, new Formula.Fraction(D(1), D(8)), Close, Implies, nextRow,
            let, Call("K", u, v), Colon, Eq, kernelValue, Comma, nextRow,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Sp, Times, Sp, Mu)), Comma, nextRow,
            let, op, Colon, Eq, Call("integralKernelOp", Mu, kernel, h),
            F.Text, Grp(Sp, F.Id("on"), Sp), space, Comma, nextRow,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, nextRow,
            Bar, new Formula.Fraction(Call("traceNorm", op, t), Root(new Formula.Fraction(m, cutoff))),
            Minus, correction, Bar, Le, Multiply(D(5), new Formula.Power(Tau, D(3))),
            End, Grp(F.Id("gathered")));
    }
}
