using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class SignedRadialEdgeCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/SignedRadialEdgeCoordinates";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed edge in the north-axis chart has exact real and axial coefficients.",
        H("Signed radial edge coordinates"),
        Blocks(Describe.Lean(
            DescribeId.Create("signed-radial-edge-coordinates"),
            DeclarationHandle.Create(Module + ".radial_edge_coordinates"),
            H("Real and oriented area coefficients"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "Use pure unit stations and the unit k axis as the pole. "
                + "The ordered raw product for the return from the pole through v and w "
                + "has real part twice one plus the two axial coordinates and their dot product. "
                + "Its axial part is twice the signed planar determinant of v followed by w. "
                + "The other imaginary coordinates vanish. The factorization uses the unit "
                + "square relations before any chart normalization or division."))),
            DescribeRole.Theorem))));
}
