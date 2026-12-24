using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCompoundBoundsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompoundBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bounds for the continued Cauchy compounds on the closed signed interval.",
        H("Square-integrable Cauchy compounds"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("continued-cauchy-scalar-majorant"),
                DeclarationHandle.Create(Prefix + "abs_continuedCauchy_le_majorant"),
                H("Uniform separable scalar bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For either sign of the parameter one denominator is bounded below by N "
                    + "and the other by the integration variable plus a positive outer coordinate. "
                    + "The weighted power bound near zero gives the inverse quarter power in that "
                    + "coordinate. The inverse-square tail contributes 1/N. "
                    + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-mem-lp"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompound_memLp"),
                H("Square integrability on the chamber"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The determinant expansion gives a factorial times a product of scalar "
                    + "majorants in the two tuples. Squaring introduces at most an inverse square "
                    + "root in each coordinate. Finite product integration gives an integrable "
                    + "bound on the product of the cubes, and hence on the product of the chambers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-positive"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompound_pos"),
                H("Pointwise positivity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In positive degree both outer Vandermondes are positive by strict ordering. "
                    + "The compactification multiplies them by a positive normalization and scale."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("continued-cauchy-compound-vandermonde-lower"),
                DeclarationHandle.Create(Prefix + "continuedCauchyCompound_vandermonde_lower"),
                H("Separated Vandermonde lower bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each reciprocal factor in the compact integral is bounded below by one half. "
                    + "Integrating the resulting bound against the squared Vandermonde gives a "
                    + "positive constant uniform in the signed parameter and both outer tuples."))),
                DescribeRole.Theorem))));
}
