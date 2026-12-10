using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class GeometricEdgeReturnDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact normal return for actual Lorentz seams",
        H("Exact normal return for actual Lorentz seams"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-seam-return-cocycle"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_return_cocycle"),
                H("The actual ordered seam product has an explicit return cocycle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Preserving the ordered axial frame eliminates axial-normal mixing. Matching the boundary ray with positive normal handedness fixes the rotation instead of assuming it."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-seam-zero-deficit-return"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/GeometricEdgeReturn.geometric_meridian_identity"),
                H("A full meridian has identity return at zero angle deficit"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The theorem requires a supplied geometric tour. Existence of an actual corner and edge atlas is not claimed."))), DescribeRole.Theorem))));
}
