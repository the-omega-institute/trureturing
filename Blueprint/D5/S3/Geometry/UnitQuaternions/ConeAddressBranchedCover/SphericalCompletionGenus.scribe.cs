using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalCompletionGenusDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalCompletionGenus";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The genus of the completed spherical development",
        H("The genus of the completed spherical development"),
        Blocks(Describe.Lean(
            DescribeId.Create("oriented-euler-genus"),
            DeclarationHandle.Create(Owner + ".spherical_development_oriented_euler_genus"),
            H("The closed oriented development has genus twenty-five"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The completed space has plane charts over all its regular points and along the filled branch disks. The finite CW structure comes from the actual closed faces and edges of the quotient. The orientation on each face induces opposite boundary directions on every glued edge. There are 48 vertices, 288 edges and 192 faces. The Euler characteristic is minus 48, and the oriented surface formula gives genus 25."))),
            DescribeRole.Theorem))));
}
