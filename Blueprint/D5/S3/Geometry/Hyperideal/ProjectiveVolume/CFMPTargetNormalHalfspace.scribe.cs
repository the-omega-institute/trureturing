using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPTargetNormalHalfspaceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPTargetNormalHalfspace", H("Exact rank-one target halfspace"), Blocks(
            Describe.Lean(DescribeId.Create("single-normal-halfspace"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPTargetNormalHalfspace.single_normal_halfspace"),
                H("Exact single-normal halfspace characterization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the stated inverse matrices with symmetric inverse and positive normal quadratic value, the sum of the image of the tangent hyperplane and the nonnegative normal ray equals the displayed halfspace. The analytic boundary chart supplies this finite algebraic cone in the geometric proof."))), DescribeRole.Theorem))));
}
