using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class ConicalCuspFirstJetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unnormalized Lorentz screen of the regular conical return has an exact first derivative.",
        H("First derivative of the conical return"),
        Blocks(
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
            Describe.Lean(DescribeId.Create("physical-regular-cap-distance"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/ConicalCuspFirstJet.regular_axis_length_angle"),
                H("The regular axial length from the angle"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The identity assumes tau squared strictly between one third and one, the polar-endpoint equation, and the unit Lorentz norm equation. Under these conditions the hyperbolic cosine of the axial distance is the angle cosine divided by twice that cosine minus one."))),
                DescribeRole.Theorem))));
}
