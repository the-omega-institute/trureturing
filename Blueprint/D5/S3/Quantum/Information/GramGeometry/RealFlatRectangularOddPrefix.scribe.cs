using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class RealFlatRectangularOddPrefixDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Leading spectral sums of real product-bounded Grams with an odd second factor.",
        H("The leading spectral sum for odd column dimension"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("real-rectangular-odd-prefix"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_rectangular_prefix_odd_le"),
                H("The sum of the first n eigenvalues is at most (n − 1)m + 1"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The real Gram is positive semidefinite and each real product-vector " +
                    "quadratic form is at most the product of the squared norms. The second " +
                    "factor has odd dimension n. The compression to the leading n eigenvectors " +
                    "gives a contracting square matrix pencil. The determinant changes sign " +
                    "on the leading covariance plane, which bounds its second eigenvalue " +
                    "and yields the stated sum."))),
                DescribeRole.Theorem))));
}
