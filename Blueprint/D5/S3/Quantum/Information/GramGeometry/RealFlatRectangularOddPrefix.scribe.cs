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
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("real-five-by-five-strict-prefix"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_lt"),
                H("The five leading eigenvalues sum to less than 21"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Equality in the odd-width estimate would give an orthogonal leading slice " +
                    "and a four-parameter family of real skew matrices of order five. The " +
                    "other unit slices would all have Gram trace four. The rank-two " +
                    "obstruction gives a unit slice with Gram trace at most two."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("real-five-by-five-polar-prefix"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/RealFlatRectangularOddPrefix.raw_product_bounded_five_by_five_prefix_le_583"),
                H("The five leading eigenvalues sum to at most 58/3"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Polar alignment of a leading slice gives a positive contraction. " +
                    "The transverse skew rank bound selects a slice whose symmetric energy " +
                    "is dominated by four thirds of the leading trace deficit. The odd " +
                    "determinant estimate controls the second eigenvalue."))),
                DescribeRole.Theorem))));
}
