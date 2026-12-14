using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCompoundAnalyticDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompoundAnalytic.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Parameter analyticity of the continued Cauchy determinant and its logarithm for fixed admissible tuples.",
        H("Analyticity at the signed endpoints"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-analytic-at"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompound_analyticAt"),
                H("Analyticity of the actual determinant"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a fixed pair of outer coordinates and a fixed parameter in the closed "
                    + "signed interval, take δ to be half the smaller positive scalar offset. "
                    + "In the complex ball of radius δ, each denominator has real part at least "
                    + "w + δ. The scalar integrand and its complex parameter derivative are "
                    + "dominated by 1/(w + δ)² and 2/(w + δ)³ on the positive half-line. "
                    + "Differentiation under the integral gives a holomorphic function. "
                    + "On the real axis its real part is the continued scalar Cauchy kernel, "
                    + "including when the two offsets coincide. The determinant expansion "
                    + "then gives analyticity on a real neighborhood at every point of the "
                    + "closed signed interval."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-log-analytic-at"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompound_log_analyticAt"),
                H("Analyticity of the logarithm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In positive dimension the compactification expresses the determinant "
                    + "as a positive scalar times the two positive outer Vandermondes and "
                    + "a positive ordered normalization. At each parameter in the closed "
                    + "signed interval, real analyticity composes with the logarithm at "
                    + "this positive value. Both endpoint statements use open real parameter "
                    + "neighborhoods for the fixed outer tuples. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711"))),
                DescribeRole.Theorem))));
}
