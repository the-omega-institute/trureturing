using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyEndpointDiagonalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Fourier/CauchyEndpointDiagonal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact inward endpoint expansion of the continued Cauchy diagonal integral.",
        H("Inward endpoint of the continued Cauchy diagonal integral"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("continued-cauchy-diag-eq-log"),
                DeclarationHandle.Create(Module + "continuedCauchy_diag_eq_log"),
                H("Logarithmic diagonal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For u > 0 and 0 ≤ δ < N, put d = 2N. The diagonal at b = N − δ is "
                    + "log((d + u − δ)/(u + δ))/(d − 2δ). Partial fractions give a difference "
                    + "of logarithms with limit zero at infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("diagonal-integral"),
                DeclarationHandle.Create(Module + "diagonalIntegral"),
                H("Diagonal integral"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The scalar Lebesgue integral over 0 < u < m of the literal continued "
                    + "Cauchy kernel at (u,u) and b = N − δ."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("diagonal-integral-eq"),
                DeclarationHandle.Create(Module + "diagonalIntegral_eq"),
                H("Exact antiderivative on the open window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For m > 0 and 0 ≤ δ < N, set d = 2N and F(t) = t log t − t, with F(0) = 0. "
                    + "The diagonal integral is [F(m+d−δ) − F(d−δ) − F(m+δ) + F(δ)]/(d−2δ). "
                    + "The endpoint δ = 0 uses the integral of log from zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("diagonal-integral-zero"),
                DeclarationHandle.Create(Module + "diagonalIntegral_zero"),
                H("Endpoint moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For N,m > 0, put d = 2N. At δ = 0 the diagonal integral is I₀/d, where "
                    + "I₀ = m log(1+d/m) + d log(1+m/d)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("diagonal-integral-loss-is-big-o"),
                DeclarationHandle.Create(Module + "diagonalIntegral_loss_isBigO"),
                H("Logarithmic loss and finite coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For fixed N,m > 0 and d = 2N, subtract the diagonal integral at δ from its "
                    + "value at zero. As δ approaches zero through positive values, the loss equals "
                    + "δ log(N/δ)/d + δ[(1+log(m/N)+log(1+m/d))/d − 2I₀/d²] "
                    + "with remainder O(δ²(1+log(N/δ))). Two bounds for log give quadratic "
                    + "remainders for the terms with positive arguments at the endpoint. "
                    + "The exact denominator accounts for the correction involving I₀. "
                    + "This is the scalar diagonal integral of equation (11), §3. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10383#issuecomment-7683110940"))),
                DescribeRole.Theorem))));
}
