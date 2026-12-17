using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTraceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyCornerTrace.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace norm of a rectangular Cauchy corner via rotated Laplace factors.",
        H("Rectangular Cauchy corners on the line"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("corner-kernel"),
                DeclarationHandle.Create(Module + "cornerKernel"),
                H("Zero-extended resolvent kernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For real a, L, and R, the kernel at (x, y) is the reciprocal of a − i(x + y) "
                    + "on (0, L) × (0, R) and zero elsewhere on the product of the two real lines."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cauchy-corner-trace"),
                DeclarationHandle.Create(Module + "cauchy_corner_trace"),
                H("Trace-norm bound for the rectangular corner"),
                StatementSource.FromAuthor(Disp(Bound())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here K is the zero-extended corner kernel and μ is Lebesgue measure. "
                        + "The witnesses certify square integrability on μ × μ and trace class "
                        + "of the native integral operator T on complex Lebesgue L². "
                        + "The trace norm is that of T with the indicated trace-class witness. "
                        + "Either length may be zero.")),
                    Paragraph(Text(
                        "Write ζ = (1 + i)/√2 and α(x) = aζ/2 + conjugate(ζ)x. "
                        + "The operator factors through the same Lebesgue L² line using the "
                        + "kernels exp(−α(x)t) and ζ exp(−α(y)t) on the respective positive-time "
                        + "rectangles. The product integral gives the resolvent since "
                        + "α(x) + α(y) = ζ(a − i(x + y)). Integrating the squared factor modulus "
                        + "first over positive time gives 1/[(a + 2x)/√2]. Integration over each "
                        + "spatial interval gives its logarithmic energy. The Hilbert–Schmidt "
                        + "product inequality gives the trace bound.")),
                    Paragraph(Text(
                        "For a = 1, the kernel is the Cauchy corner in distances to a true cell "
                        + "boundary in Appendix H, in the section Cauchy cuts and equal cells. "
                        + "https://github.com/the-omega-institute/trureturing-books/issues/10041#issuecomment-7639933522"))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Root(Formula argument) => Seq(Sqrt, Grp(argument));

    private static Formula LogEnergy(Formula a, Formula length) =>
        Call("log", Seq(D(1), Plus, new Formula.Fraction(Multiply(D(2), length), a)));

    private static Formula Bound()
    {
        var a = F.Id("a");
        var l = F.Id("L");
        var r = F.Id("R");
        var h = F.Id("h");
        var j = F.Id("j");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernel = Call("cornerKernel", a, l, r);
        var measure = Seq(Mu, Sp);
        var op = Call("integralKernelOp", measure, kernel, h);
        var bound = Multiply(new Formula.Fraction(D(1), Root(D(2))),
            Root(Multiply(LogEnergy(a, l), LogEnergy(a, r))));
        return Seq(Forall, Sp, a, Comma, l, Comma, r, Colon, reals, Comma, Sp,
            D(0), Lt, Sp, a, Implies, Sp, D(0), Le, Sp, l, Implies, Sp, D(0), Le, Sp, r, Implies, Sp,
            Exists, Sp, h, Colon, Call("MemLp", kernel, D(2), Seq(measure, Times, Sp, measure)), Comma, Sp,
            Exists, Sp, j, Colon, Call("IsTraceClass", op), Comma, Sp,
            new Formula.Relation(Call("traceNorm", op, j), FormulaRelationOperator.LessThanOrEqual, bound));
    }
}
