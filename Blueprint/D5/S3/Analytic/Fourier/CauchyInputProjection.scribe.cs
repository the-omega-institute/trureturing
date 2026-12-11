using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyInputProjectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A common polynomial input projection for Cauchy kernel restrictions.",
        H("Polynomial projection for the rational Cauchy kernel"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("common-input-projection"),
                DeclarationHandle.Create("D5/S3/Analytic/Fourier/CauchyInputProjection.cauchy_input_projection"),
                H("A common rank bound and relative Hilbert–Schmidt residual"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a bounded real interval partitioned almost everywhere into n measurable cells. Each cell lies within distance a/2 of its chosen center, with a positive. The orthogonal projection onto the span of the first m centered monomials on each cell, extended by zero, has rank at most m times n.")),
                    Paragraph(Text(
                        "On complex L2 of the real line, the operator L uses the rational Cauchy kernel with denominator 2*pi*(a-i*(u-v)), with the input interval and output set imposed by indicators. For every output set whose restricted kernel belongs to L2 of the product measure, this same projection J bounds the squared Hilbert–Schmidt norm of L times (1-J) by (1/4)^m times that of L. The full real line and the exterior of the interval use the same input space and projection.")),
                    Paragraph(Text(
                        "In each cell the finite geometric sum gives a polynomial row approximation. Its remainder is the exact Cauchy row multiplied by the mth power of the expansion ratio, whose modulus is at most 1/2. Conjugating the coefficients gives an approximation to the row representing the integral functional. Best approximation and a Hilbert basis sum transfer this row estimate to the operator."))),
                DescribeRole.Theorem))));
}
