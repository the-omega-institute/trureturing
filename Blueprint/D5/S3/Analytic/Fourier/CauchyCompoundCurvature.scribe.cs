using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCompoundCurvatureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompoundCurvature.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real derivatives and log curvature of the continued Cauchy determinant.",
        H("Log curvature of the continued Cauchy compound"),
        Blocks(
            Entry("derivatives", "First and second derivatives of the determinant",
                "For fixed ordered outer tuples, every signed parameter in [−N,N] lies in an "
                + "open interval of positive real offsets. On a smaller closed interval times "
                + "the closed unit cube the reciprocal factors and their first two derivatives "
                + "are bounded. Differentiation under the ordered chamber integral gives the "
                + "first derivative weighted by the score and the second derivative weighted "
                + "by the squared score plus the reciprocal Hessian."),
            Entry("logCurvature", "Tilted Hessian and centered score square",
                "The determinant has a positive parameter-independent prefactor and a positive "
                + "normalizer. The logarithmic derivatives give equation (5), with the score "
                + "as a signed difference of reciprocals and the Hessian as a sum of squares. "
                + "The variance term is the mean of the centered score squared. "
                + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711"),
            Entry("logCurvature_gap", "Strict curvature gap",
                "Each paired reciprocal square bounds its quadratic polynomial in the signed "
                + "coefficient. The sum of the paired linear terms is positive on the ordered "
                + "chamber. The second and fourth power-sum comparisons against the untilted "
                + "Vandermonde law give the strict quantitative gap in equation (6)."))));

    private static DocumentBlock Entry(string name, string title, string body) => Describe.Lean(
        DescribeId.Create("continued-cauchy-compound-" + name.ToLowerInvariant().Replace('_', '-')),
        DeclarationHandle.Create(Prefix + "continuedCauchyCompound_" + name),
        H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(body))), DescribeRole.Theorem);
}
