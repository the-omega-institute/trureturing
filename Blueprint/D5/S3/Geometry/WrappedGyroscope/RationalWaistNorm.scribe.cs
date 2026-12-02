using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.WrappedGyroscope;

internal sealed class RationalWaistNormDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two calibrated waist lists with equal half-angle sums have the same rational edge-norm square class when the cosine of that sum is nonzero.",
        H("Norm square classes of rational waist paths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("adjacent-length-ratio"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.adjacent_length_ratio"),
                H("Orthogonal rational waist projections have commensurable lengths"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At a rational unit waist normal, two perpendicular tangent projections have a rational scalar triple product with the normal.")),
                    Paragraph(Text("Its absolute value is the product of the two positive projection lengths, so their ratio is rational."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("edge-norm-square-factor"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.edge_norm_square_factor"),
                H("One rational square rescales the product of edge norms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write the tangent of each half angle as a rational coefficient times a common radical.")),
                    Paragraph(Text("The real and imaginary coefficients of the angle sum obey a rational recurrence. The real coefficient rescales the edge norm product to the squared cosine of the total half angle."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("equal-length-norm-class"),
                DeclarationHandle.Create(
                    "D5/S3/Geometry/WrappedGyroscope/RationalWaistNorm.equal_length_norm_class"),
                H("Equal calibrated half-angle sums with nonzero cosine give the same norm square class"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Each list is calibrated against one real tangent radical with rational square. The radicals may differ. Equal total half angles give the same squared cosine.")),
                    Paragraph(Text("When this cosine is nonzero, both rational multipliers are nonzero and yield a common rational edge norm after rescaling."))),
                DescribeRole.Theorem))));
}
