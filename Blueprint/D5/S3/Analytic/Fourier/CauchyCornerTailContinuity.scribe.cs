using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCornerTailContinuityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyCornerTailContinuity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full trace-norm continuity in the real regularizer of a Cauchy input tail.",
        H("Trace-norm continuity of a Cauchy corner tail"),
        Blocks(Describe.Lean(
            DescribeId.Create("cauchy-corner-tail-regularizer-trace-norm"),
            DeclarationHandle.Create(Module + "cauchy_corner_tail_regularizer_trace_norm"),
            H("Full trace-norm estimate for two real regularizers"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The operators act on complex Lebesgue L² of the real line. Each kernel is "
                    + "the reciprocal of a − i(u + v), with the corresponding real regularizer, "
                    + "on (0, m) × (N, ∞) and zero elsewhere. The statement applies at zero and "
                    + "negative regularizers and includes the empty output interval at m = 0.")),
                Paragraph(Text(
                    "The difference of the physical kernels is the composition of two "
                    + "Hilbert–Schmidt kernels. Each contains a square-root time weight and a "
                    + "decaying exponential, with the spatial decay split at N/2. The input "
                    + "factor also contains i times the difference of the unit complex phases "
                    + "divided by time. The exact Laplace integral recovers the kernel difference, "
                    + "and the unit-circle chord bound controls that multiplier by |a − c|. "
                    + "Before the multiplier, the squared factor energies are m/[N(N+2m)] "
                    + "and 1/(2N). The trace-ideal product inequality gives the bound. "
                    + "Kernel linearity and comparison with regularizer 1 give the individual "
                    + "trace-class witnesses.")),
                Paragraph(Text(
                    "This estimate applies to the physical cutoff in Omega Unification, "
                    + "Appendix H. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7665216478"))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Statement()
    {
        var a = F.Id("a");
        var c = F.Id("c");
        var m = F.Id("m");
        var n = F.Id("N");
        var hA = F.Id("hA");
        var hC = F.Id("hC");
        var tA = F.Id("tA");
        var tC = F.Id("tC");
        var tD = F.Id("tD");
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var kernelA = Call("tailKernel", a, m, Call("Ioi", n));
        var kernelC = Call("tailKernel", c, m, Call("Ioi", n));
        var opA = Call("integralKernelOp", Mu, kernelA, hA);
        var opC = Call("integralKernelOp", Mu, kernelC, hC);
        var diff = Seq(opA, Minus, opC);
        var productMeasure = Seq(Mu, Times, Sp, Mu);
        var twiceN = Multiply(D(2), n);
        var twiceM = Multiply(D(2), m);
        var bound = Multiply(new Formula.Fraction(new Formula.Absolute(Seq(a, Minus, c)), twiceN),
            Seq(Sqrt, Grp(new Formula.Fraction(twiceM, Seq(n, Plus, twiceM)))));
        return Seq(Forall, Sp, a, Comma, c, Comma, m, Comma, n, Colon, reals, Comma, Sp,
            D(0), Le, Sp, m, Implies, Sp, D(0), Lt, Sp, n, Implies, Sp,
            Exists, Sp, hA, Colon, Call("MemLp", kernelA, D(2), productMeasure), Comma, Sp,
            Exists, Sp, hC, Colon, Call("MemLp", kernelC, D(2), productMeasure), Comma, Sp,
            Exists, Sp, tA, Colon, Call("IsTraceClass", opA), Comma, Sp,
            Exists, Sp, tC, Colon, Call("IsTraceClass", opC), Comma, Sp,
            Exists, Sp, tD, Colon, Call("IsTraceClass", diff), Comma, Sp,
            new Formula.Relation(Call("traceNorm", diff, tD), FormulaRelationOperator.LessThanOrEqual, bound));
    }
}
