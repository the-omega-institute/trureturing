using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalBottleBranchValuesDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalBottleBranchValues";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four branch fibers over the Klein bottle",
        H("The four branch fibers over the Klein bottle"),
        Blocks(Describe.Lean(
            DescribeId.Create("four-bottle-branch-fibers"),
            DeclarationHandle.Create(Owner + ".spherical_development_bottle_branch_fibers"),
            H("Each bottle cone point has twelve lifts of local degree two"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The original cone points are distinguished by their vertex weights in the bottle quotient. Each of the four points has twelve lifts. Its cap glues six quarter disks. The cap around a lift glues twelve quarter disks, and forgetting the frame reduces the quarter index modulo six. In the filled disk charts the projection preserves radius and doubles angle, including at the center and along the radial seams."))),
            DescribeRole.Theorem))));
}
