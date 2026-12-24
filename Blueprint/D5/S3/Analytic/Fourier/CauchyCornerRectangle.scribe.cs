using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerRectangleDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyCornerRectangle.";
    private const string Source = "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7642171826";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace-norm comparison and half-line convergence for a Cauchy corner with fixed output.",
        H("Rectangular Cauchy corners"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cauchy-corner-rectangle-comparison"),
                DeclarationHandle.Create(Module + "cauchy_corner_rectangle_comparison"),
                H("Signed logarithmic comparison"),
                StatementSource.FromAuthor(Disp(Comparison())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "All operators act on complex Lebesgue L² on the real line. The output "
                        + "interval is (0, m) and the input set J contains that interval. "
                        + "Both kernels use the reciprocal of a − i(u + v) on their supports "
                        + "and vanish elsewhere. μ denotes Lebesgue measure.")),
                    Paragraph(Text(
                        "Right multiplication by the indicator of (0, m) gives the square "
                        + "operator and contracts the full trace norm. Splitting the input "
                        + "at m writes the rectangular operator as the square plus the tail "
                        + "on J ∩ (m, ∞). The endpoint has measure zero. The signed bounds "
                        + "combine the square comparison with the trace norm of that tail.")),
                    Paragraph(Text("See the square and compression subsection of " + Source))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-unit-rectangle-centered-bounds"),
                DeclarationHandle.Create(Module + "cauchy_corner_unit_rectangle_centered_bounds"),
                H("Centered trace norm at unit regularizer"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The lower logarithmic deviation is strictly positive at every positive short width. Let r ≥ 0 and take a measurable input set J between (0, r) and (0, ∞). "
                    + "The trace norm minus log(1 + 2r)/2 lies between zero and "
                    + "√2(1 − exp(−2)/2) + √π√(r/(1 + r)). The short square gives the lower "
                    + "bound and the remaining input contributes at most the tail bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-half-line-convergence"),
                DeclarationHandle.Create(Module + "cauchy_corner_half_line_convergence"),
                H("Half-line limit in trace norm"),
                StatementSource.FromAuthor(Disp(Convergence())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix the output interval (0, m). The finite input interval (0, N) "
                        + "and the tail (N, ∞) partition the positive half-line up to the null "
                        + "endpoint N. Their zero-extended operators therefore add to the "
                        + "half-line operator. ofOperator places each operator in the trace-class "
                        + "space with its full trace norm. The bound on the difference tends "
                        + "to zero as the real cutoff N tends to infinity. For m = 0 the "
                        + "output support is empty and the difference is zero.")),
                    Paragraph(Text("See fixed-output truncation in the square and compression subsection of "
                        + Source))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula KernelOp(Formula kernel, Formula witness) =>
        Call("integralKernelOp", Mu, kernel, witness);

    private static Formula KernelLp(Formula kernel) =>
        Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu));

    private static Formula TailBound(Formula a, Formula m, Formula cutoff) =>
        Multiply(Seq(Sqrt, Grp(Pi)),
            Seq(Sqrt, Grp(new Formula.Fraction(m, Seq(a, Plus, cutoff)))));

    private static Formula Comparison()
    {
        var a = F.Id("a");
        var m = F.Id("m");
        var j = F.Id("J");
        var h = F.Id("h");
        var t = F.Id("t");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernel = Call("tailKernel", a, m, j);
        var op = KernelOp(kernel, h);
        var root = Seq(Sqrt, Grp(D(2)));
        var value = Multiply(new Formula.Fraction(D(1), D(2)),
            Call("log", Seq(D(1), Plus, new Formula.Fraction(Multiply(D(2), m), a))));
        var error = Seq(Call("traceNorm", op, t), Minus, value);
        return Seq(Forall, Sp, a, Comma, m, Colon, reals, Comma, Sp,
            Forall, Sp, j, Colon, Call("Set", reals), Comma, Sp,
            D(0), Lt, Sp, a, Implies, Sp, D(0), Le, Sp, m, Implies, Sp,
            Call("MeasurableSet", j), Implies, Sp,
            Call("Subset", Call("Ioo", D(0), m), j), Implies, Sp,
            Call("Subset", j, Call("Ioi", D(0))), Implies, Sp,
            Exists, Sp, h, Colon, KernelLp(kernel), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", op), Comma, Sp,
            Open, Minus, root, Le, Sp, error, Sp, Land, Sp,
            error, Le, Sp, root, Plus, TailBound(a, m, m), Close);
    }

    private static Formula Convergence()
    {
        var a = F.Id("a");
        var m = F.Id("m");
        var n = F.Id("N");
        var h = F.Id("h");
        var t = F.Id("t");
        var k = F.Id("k");
        var u = F.Id("u");
        var d = F.Id("d");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var halfKernel = Call("tailKernel", a, m, Call("Ioi", D(0)));
        var finiteKernel = Call("cornerKernel", a, m, n);
        var tailKernel = Call("tailKernel", a, m, Call("Ioi", n));
        var half = KernelOp(halfKernel, h);
        var finite = KernelOp(finiteKernel, Call("k", n));
        var halfTrace = Call("ofOperator", half, t);
        var finiteTrace = Call("ofOperator", finite, Call("u", n));
        var allCutoffs = Seq(Forall, Sp, n, Colon, reals, Comma, Sp);
        var difference = Seq(allCutoffs, D(0), Le, Sp, n, Implies, Sp,
            Exists, Sp, d, Colon, KernelLp(tailKernel), Comma, Sp,
            Open, half, Minus, finite, Eq, KernelOp(tailKernel, d), Sp, Land, Sp,
            Call("norm", Seq(halfTrace, Minus, finiteTrace)), Le, Sp, TailBound(a, m, n), Close);
        return Seq(Forall, Sp, a, Comma, m, Colon, reals, Comma, Sp,
            D(0), Lt, Sp, a, Implies, Sp, D(0), Le, Sp, m, Implies, Sp,
            Exists, Sp, h, Colon, KernelLp(halfKernel), Comma, Sp,
            Exists, Sp, t, Colon, Call("IsTraceClass", half), Comma, Sp,
            Exists, Sp, k, Colon, Open, allCutoffs, KernelLp(finiteKernel), Close, Comma, Sp,
            Exists, Sp, u, Colon, Open, allCutoffs, Call("IsTraceClass", finite), Close, Comma, Sp,
            Open, Open, difference, Close, Sp, Land, Sp,
            Call("Tendsto", Seq(Open, n, Sp, Mapsto, Sp, finiteTrace, Close),
                F.Id("atTop"), Call("nhds", halfTrace)), Close);
    }
}
