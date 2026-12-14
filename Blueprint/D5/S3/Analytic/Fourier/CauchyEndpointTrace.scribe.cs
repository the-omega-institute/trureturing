using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyEndpointTraceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyEndpointTrace.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The trace of the signed continued Cauchy window operator.",
        H("Signed Cauchy window trace"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("window-kernel-factorization"),
                DeclarationHandle.Create(Module + "window_kernel_factorization"),
                H("Pointwise factorization on the closed shift interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Fix N,m > 0 and −N ≤ b ≤ N. The smaller denominator offset takes "
                    + "weight w^(1/4), and the larger takes w^(−1/4), for w > 0. The squared "
                    + "row masses admit integrable bounds of order w^(−1/2) near zero and "
                    + "w^(−3/2) at infinity. The reciprocal weights cancel pointwise. "
                    + "The resulting integral gives the literal zero-extended kernel, "
                    + "including at every diagonal point and at both signed endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("window-operator-trace"),
                DeclarationHandle.Create(Module + "window_operator_trace"),
                H("Mixed Gram operator and diagonal trace"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On complex Lebesgue L², the zero-extended integral kernel operator "
                    + "equals the adjoint of the left factor operator times the right "
                    + "factor operator. Both factors are Hilbert–Schmidt. Parseval and "
                    + "Fubini give the trace as the integral of the literal diagonal on "
                    + "the open window. For b = N−δ this scalar integral is diagonalIntegral, "
                    + "whose finite part is given by diagonalIntegral_loss_isBigO. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10383#issuecomment-7683110940"))),
                DescribeRole.Theorem))));
}
