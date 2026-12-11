using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class PhysicalSupportClearanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp physical support clearance for edge charts",
        H("Sharp physical support clearance for edge charts"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-physical-sphere-clearance"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.rest_sphere_clearance"),
                H("The signed support remains positive on every direction precisely before contact"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Lorentz norm of the inward unit normal determines the Euclidean norm of its tangent component. The opposite component direction realizes the sharp radial cutoff exactly."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cfmp-interpolated-support-margin"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/PhysicalSupportClearance.interpolated_margin"),
                H("Endpoint pairings yield a uniform clearance along a physical edge segment"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact hyperboloid interpolation bound gives one radius for the inactive supports of all developed patches on a finite edge segment. An active polar cap remains in the chart inequalities."))), DescribeRole.Theorem))));
}
