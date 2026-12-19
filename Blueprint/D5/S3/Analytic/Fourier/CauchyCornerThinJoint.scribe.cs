using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerThinJointDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint quartic estimates and uniform thin-side deficit for the full Cauchy trace norm.",
        H("Joint thin-side Cauchy trace-norm estimates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-corner-thin-joint"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_joint"),
                H("Quartic and mixed errors for finite sides"),
                StatementSource.FromAuthor(JointStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "On each side write q(u) = (1 − iu)⁻¹ and g(u) = u q(u)². "
                        + "The two rank-one kernels q(u)q(v) and −g(u)g(v) approximate the full operator. "
                        + "The residual is the original operator multiplied on each side by the "
                        + "square of the supported coordinate times q. Its trace norm is at most "
                        + "r²s²n by the trace-ideal inequality.")),
                    Paragraph(Text(
                        "The exact two-row Gram formula uses the determinant of each pair (q, g). "
                        + "The scalar moment estimates give the quartic and mixed errors after "
                        + "division by E₀. Multiplication by √(arctan s / s) gives the second normalization. "
                        + "[Reviewed joint estimate](https://github.com/the-omega-institute/"
                        + "trureturing-books/issues/10078#issuecomment-7651671744)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-thin-uniform-deficit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyCornerThinJoint.cauchy_corner_thin_uniform_deficit"),
                H("Uniform relative deficit"),
                StatementSource.FromAuthor(DeficitStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "When s ≤ 1/20, the mixed error is at most r(r + s)/12. The resulting "
                        + "deficit interval lies inside the uniform interval since s ≤ r + s ≤ 2s. "
                        + "When s > 1/20, r ≤ 1/19200 implies r ≤ ℓ/960, so the separated deficit "
                        + "theorem applies. Its half-line branch applies directly."))),
                DescribeRole.Theorem))));

    private static readonly Formula Reals = Seq(Mathbb, Grp(F.Id("R")));
    private static readonly Formula Let = Seq(Operatorname, Grp(F.Id("let")), Sp);
    private static readonly Formula Trace = Call("traceNorm", F.Id("T"), F.Id("t"));
    private static readonly Formula NextRow = Seq(RowBreak, Grp());

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula OpenInterval(Formula upper) => Seq(Open, D(0), Comma, Sp, upper, Close);
    private static Formula Sq(Formula x) => new Formula.Power(x, D(2));
    private static Formula Abs(Formula x) => Call("abs", x);

    private static Formula OnRealLine(Formula statement) => Disp(Seq(
        Begin, Grp(F.Id("gathered")),
        Let, Mu, Colon, Eq, F.Text, Grp(F.Id("Lebesgue"), Sp, F.Id("measure"), Sp, F.Id("on"), Sp),
        Reals, Comma, NextRow,
        statement,
        End, Grp(F.Id("gathered"))));

    private static Formula KernelWitnesses(Formula r, Formula input)
    {
        var k = F.Id("K");
        var u = F.Id("u");
        var v = F.Id("v");
        var h = F.Id("h");
        var op = F.Id("T");
        var t = F.Id("t");
        var support = Seq(OpenInterval(r), Sp, Times, Sp, input);
        var indicator = new Formula.Subscript(Seq(Mathbf, Grp(D(1))), support);
        var kernel = new Formula.Fraction(Seq(indicator, Open, u, Comma, Sp, v, Close),
            Seq(D(1), Minus, F.Id("i"), Open, u, Plus, v, Close));
        var space = Seq(Sq(F.Id("L")), Open, Reals, Comma, Sp, Mu, Comma, Sp,
            Mathbb, Grp(F.Id("C")), Close);
        return Seq(
            Let, Call("K", u, v), Colon, Eq, kernel, Comma, NextRow,
            Exists, Sp, h, Colon, Call("MemLp", k, D(2), Seq(Mu, Sp, Times, Sp, Mu)), Comma, NextRow,
            Let, op, Colon, Eq, Call("integralKernelOp", Mu, k, h),
            F.Text, Grp(Sp, F.Id("on"), Sp), space, Comma, NextRow,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, NextRow);
    }

    private static Formula JointStatement()
    {
        var r = F.Id("r");
        var s = F.Id("s");
        var delta = F.DeltaLower;
        var n = F.Id("n");
        var e0 = new Formula.Subscript(F.Id("E"), D(0));
        var rs = Multiply(r, s);
        var width = Seq(r, Plus, s);
        var scale = Seq(Sqrt, Grp(Multiply(r, Call("arctan", s))));
        var delta4 = new Formula.Power(delta, D(4));
        var centered = Abs(Seq(new Formula.Fraction(n, e0), Minus, Open, D(1), Minus,
            new Formula.Fraction(Multiply(r, delta), D(6)), Close));
        var geometric = Abs(Seq(new Formula.Fraction(n, Seq(Sqrt, Grp(rs))), Minus,
            Open, D(1), Minus, new Formula.Fraction(Seq(Sq(r), Plus, rs, Plus, Sq(s)), D(6)), Close));
        return OnRealLine(Seq(Forall, Sp, r, Comma, Sp, s, Colon, Reals, Comma, Sp,
            Open, D(0), Lt, Sp, r, Le, Sp, s, Sp, Land, Sp,
            width, Le, Sp, new Formula.Fraction(D(1), D(2)), Close, Implies, NextRow,
            KernelWitnesses(r, OpenInterval(s)),
            Let, delta, Colon, Eq, width, Comma, Quad, Sp,
            n, Colon, Eq, Trace, Comma, Quad, Sp,
            e0, Colon, Eq, scale, Comma, NextRow,
            Open, centered, Le, Sp, Multiply(D(2), delta4), Sp, Land, NextRow,
            centered, Le, Sp, Multiply(Multiply(D(7), r), new Formula.Power(delta, D(3))), Sp, Land, NextRow,
            geometric, Le, Sp, Multiply(D(3), delta4), Close));
    }

    private static Formula DeficitStatement()
    {
        var r = F.Id("r");
        var s = F.Id("s");
        var j = F.Id("J");
        var theta = F.Theta;
        var ell = F.Ell;
        var rell = Multiply(r, ell);
        var finite = Seq(Exists, Sp, s, Colon, Reals, Comma, Sp,
            r, Le, Sp, s, Sp, Land, Sp, j, Eq, OpenInterval(s), Sp, Land, Sp,
            theta, Eq, Call("arctan", s), Sp, Land, Sp, ell, Eq, Call("min", s, D(1)));
        var half = Seq(j, Eq, OpenInterval(Infty), Sp, Land, Sp,
            theta, Eq, new Formula.Fraction(Pi, D(2)), Sp, Land, Sp, ell, Eq, D(1));
        var scale = Seq(Sqrt, Grp(Multiply(r, theta)));
        return OnRealLine(Seq(Forall, Sp, r, Colon, Reals, Comma, Sp,
            Forall, Sp, j, Colon, Call("Set", Reals), Comma, Sp,
            Forall, Sp, theta, Comma, Sp, ell, Colon, Reals, Comma, NextRow,
            D(0), Lt, Sp, r, Le, Sp, new Formula.Fraction(D(1), new Formula.Number(19200)),
            Implies, NextRow,
            Open, Open, finite, Close, Sp, Lor, Sp, Open, half, Close, Close, Implies, NextRow,
            KernelWitnesses(r, j),
            new Formula.Fraction(rell, new Formula.Number(240)), Le, Sp,
            D(1), Minus, new Formula.Fraction(Trace, scale), Le, Sp, new Formula.Fraction(rell, D(2))));
    }
}
