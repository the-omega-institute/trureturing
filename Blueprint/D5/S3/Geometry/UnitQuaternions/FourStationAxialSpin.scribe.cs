using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class FourStationAxialSpinDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/FourStationAxialSpin";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed four-station Hamilton return measures the oriented volume along its endpoint axis.",
        H("The axial Spin of a four-station return"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("four-station-signed-axial-dot"),
                DeclarationHandle.Create(Module + ".raw_axialDot"),
                H("Signed endpoint projection"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Start at the unit quaternion and visit a, b, c before returning by the direct arc. "
                    + "Multiply the left Hamilton factors with the later factors on the left. "
                    + "The imaginary part of this unnormalized product dotted with Im(c) is "
                    + "twice 1 + Re(c) times the oriented determinant of Im(a), Im(b), Im(c). "
                    + "The proof splits the return into two fans. The two adjacent factors on the "
                    + "common diagonal multiply to the real scalar 2(1 + Re(b)). "
                    + "At the antipodal middle station the return factors into two pure "
                    + "imaginary differences and its axial projection vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("four-station-return-normalizer"),
                DeclarationHandle.Create(Module + ".rawReturn_normSq"),
                H("Normalization of the return"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each edge factor has squared norm twice one plus the signed overlap. "
                    + "Multiplication of the four factors gives the exact product of these "
                    + "normalizers, including the direct return edge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("four-station-normalized-axial"),
                DeclarationHandle.Create(Module + ".axialComponent_sq_mul"),
                H("The normalized axial square"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The endpoint direction is Im(c) divided by its positive norm. "
                    + "Normalizing the return and this direction leaves the squared axial "
                    + "component times four times the direct deficit and the three shifted "
                    + "leg overlaps equal to the oriented volume squared. This is the "
                    + "four-vertex identity used for the four-station spectral comparison."))),
                DescribeRole.Theorem))));
}
