using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class ConicalCuspFirstJetDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef RidgeLength =
        LibraryNoteRef.Create("D5/L/Convexity/kojimamiyamoto1991geodesicboundary");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unnormalized Lorentz screen of the regular conical return has an exact first derivative.",
        H("First derivative of the conical return"),
        Blocks(
            Paragraph(Text("The reflection formulas, first-order coefficients, and regular cap calculation are due to Wenlin Zhang. The projection of the iterated physical return and the derivative of the rational screen product identify where those coefficients apply.")),
            Describe.Lean(DescribeId.Create("physical-return-screen"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_screenAction"),
                H("The screen reads the iterated physical reflection pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The screen records tau times the time coordinate minus the first spatial coordinate, and the sum of the two remaining spatial coordinates. A pair applies the negative-face reflection first and the positive-face reflection second. If three minus tau squared is nonzero, repeating the pair projects to the corresponding power of the screen product at parameter one minus tau squared."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-return-derivative"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.actualScreenReturn_hasDerivAt"),
                H("The entrywise derivative at the cusp"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For m pairs, the rational screen product at zero is the shear with lower-left entry four times m. Its derivative with respect to the screen parameter has diagonal entries minus four times m squared, top-right entry minus twice m, and lower-left entry minus the sum of sixteen times m cubed and twice m divided by three. The parameter is one minus tau squared. The value and derivative are taken in the unnormalized screen."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-return-axial-coordinates"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.physicalReturn_axialCoordinates"),
                H("The complementary axial coordinates are fixed"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each reflection fixes the time coordinate minus tau times the first spatial coordinate, and the difference of the other two spatial coordinates. The iterated pair preserves both."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-screen-rotation"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.rotation_conjugate"),
                H("A rescaled screen gives a planar rotation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "At a nonzero scale whose square is half the deformation parameter, the rescaled reflection pair is a rotation with cosine and sine from the double-angle formulas. The scale vanishes at the cusp."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("physical-regular-cap-distance"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.regular_axis_cap_pairing"),
                H("The regular axial pairing from the angle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(RidgeLength),
                Blocks(Paragraph(Text(
                    "For opposite axial endpoints with complementary coordinates of opposite sign, the left side is their negative Lorentz pairing. On the future unit sheet it is the hyperbolic cosine of the axial distance. The cap plane and unit-norm equations force tau squared between one third and one. The pairing is the angle cosine divided by twice that cosine minus one."))),
                DescribeRole.Theorem))));
}
