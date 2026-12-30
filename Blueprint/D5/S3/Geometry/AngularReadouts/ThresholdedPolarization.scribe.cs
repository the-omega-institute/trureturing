using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class ThresholdedPolarizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A sharp threshold for real unit-vector recovery from clipped coordinate and signed-pair intensities.",
        H("Thresholded coordinate and signed-pair recovery"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-thresholded-polarization"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/ThresholdedPolarization.sharp_threshold"),
                H("Sharp threshold for recovery up to sign"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a real unit vector with n at least two coordinates, read each coordinate square and the squares of each pairwise sum and difference divided by two. Each labeled reading retains the positive part after subtracting a common nonnegative threshold. These readings determine the vector up to an overall sign exactly when twice the threshold times the number of other coordinates is at most one.")),
                    Paragraph(Text("Use a coordinate of largest absolute value as an anchor. A positive axis reading determines its magnitude. If all axis readings vanish under the bound, the unit norm determines that every coordinate square equals the threshold. Fix the anchor to be positive. For any other nonzero coordinate, the larger signed-pair intensity lies strictly above threshold, even at equality in the bound. Its label determines the relative sign and its retained value gives the magnitude. The same comparison rules out equality of two readouts when only one of the corresponding coordinates is zero.")),
                    Paragraph(Text("Above the bound, take two vectors with n minus one equal positive coordinates and one sufficiently small coordinate of opposite signs, scaled to unit norm. Both pair readings involving the small coordinate vanish, while all axes and the remaining pairs agree. The vectors differ even up to an overall sign."))),
                DescribeRole.Theorem)),
        []));
}
