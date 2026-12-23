using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FixedPoint;

internal sealed class StrictBoxFaceZeroDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A continuous vector field with strict opposite-face signs has an interior zero.",
        H("Strict opposite-face zero in a cube"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-cube-face-zero"),
                DeclarationHandle.Create("D5/S3/Geometry/FixedPoint/StrictBoxFaceZero.strict_face_zero"),
                H("An interior common zero of the coordinate functions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On the closed n-dimensional unit cube let each coordinate of the real vector field be continuous, strictly positive on the corresponding lower face and strictly negative on the upper face. There is a point at which all coordinates are strictly between zero and one and every component of the field vanishes. A continuous coordinatewise clamp of x+F(x) maps the cube to itself. The cube fixed point follows by retraction from a containing simplex. At that fixed point the strict boundary signs exclude both coordinate endpoints."))), DescribeRole.Theorem))));
}
