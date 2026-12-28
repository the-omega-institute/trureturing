using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPRadialBoundaryTargetDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPRadialBoundaryTarget", H("Strict original Gram radial boundary gap"), Blocks(
            Describe.Lean(DescribeId.Create("radial-strong-bound"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPRadialBoundaryTarget.radial_strong_bound"),
                H("Exact strong radial determinant bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The original six-cosh Gram determinant defect is bounded below by the exact radial interpolation with the smaller of sixteen and the endpoint defect."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("radial-linear-gap"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPRadialBoundaryTarget.radial_linear_gap"),
                H("Uniform linear gap at the closed radial boundary"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative original endpoint defect and a radial fraction between zero and one, the defect is at least sixteen times one minus that fraction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("radial-boundary-strict"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPRadialBoundaryTarget.radial_boundary_strict"),
                H("Strict radial entry into the genuine domain"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A strictly shortened radial vector with a nonnegative original endpoint defect has strictly positive defect. This is the literal Gram statement; global ordinary-target closure is proved separately."))), DescribeRole.Theorem))));
}
