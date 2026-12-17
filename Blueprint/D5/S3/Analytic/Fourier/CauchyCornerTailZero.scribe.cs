using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailZeroDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact full trace norm of the zero-regularizer Cauchy input tail.",
        H("Exact trace norm at zero regularization"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-tail-zero-trace-norm"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/Fourier/CauchyCornerTailZero.cauchy_corner_tail_zero_trace_norm"),
            H("Exact full trace norm of the Cauchy tail at zero"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "On complex Lebesgue L² of the real line, the kernel is i/(u + v) on "
                    + "(0, m) × (N, ∞) and zero elsewhere. The formula includes m = 0, "
                    + "where the output interval is empty and the operator is zero.")),
                Paragraph(Text(
                    "For m > 0, put H = √(m(N + m)), k = H − m, c = 2H and b = 1 + 2m/k. "
                    + "The output coordinate c/(u + k) − 1 and the input coordinate "
                    + "c/(v − k) + 1 each range over (1, b). Weight the Laplace features "
                    + "by the square roots of the absolute derivatives of these coordinates. "
                    + "Their cross product gives the physical kernel up to the phase i, "
                    + "and scalar substitution gives identical Gram operators on the time variable.")),
                Paragraph(Text(
                    "Writing F and G for the output and input feature operators, "
                    + "the equality FF* = GG* gives |F*G| = G*G by uniqueness of the "
                    + "positive square root. Its trace is the squared Hilbert–Schmidt "
                    + "norm of G. Integrating in time and substituting the input coordinate "
                    + "gives the integral of 1/(2r) over (1, b), which equals half the logarithm of b.")),
                Paragraph(Text(
                    "This is the trace-norm identity for the physical cutoff in Omega "
                    + "Unification, Appendix H. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7665216478"))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Statement()
    {
        var m = F.Id("m");
        var n = F.Id("N");
        var hK = F.Id("hK");
        var hD = F.Id("hD");
        var ratio = new Formula.Fraction(m, n);
        var kernel = Call("tailKernel", D(0), m, Call("Ioi", n));
        var op = Call("integralKernelOp", Mu, kernel, hK);
        var value = Call("log", Seq(Sqrt, Grp(Seq(D(1), Plus, ratio)), Plus, Sqrt, Grp(ratio)));
        return Seq(Forall, Sp, m, Comma, n, Colon, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp,
            D(0), Le, Sp, m, Implies, Sp, D(0), Lt, Sp, n, Implies, Sp,
            Exists, Sp, hK, Colon, Call("MemLp", kernel, D(2), Seq(Mu, Times, Sp, Mu)), Comma, Sp,
            Exists, Sp, hD, Colon, Call("IsTraceClass", op), Comma, Sp,
            new Formula.Relation(Call("traceNorm", op, hD), FormulaRelationOperator.Equal, value));
    }
}
