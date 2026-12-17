using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalPuncturedCoverDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalPuncturedCover";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The connected covering of the punctured bottle",
        H("The connected covering of the punctured bottle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("regular-projection-cover"),
                DeclarationHandle.Create(Owner + ".regularProjection_cover"),
                H("Covering projection after removing the vertices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Restrict the projection to the punctured bottle and its full inverse image. The local "
                + "covering theorem supplies covering charts in these two subspace topologies."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("punctured-frame-space-path-connected"),
                DeclarationHandle.Create(Owner + ".punctured_frame_space_path_connected"),
                H("The punctured frame surface is path connected"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Points over a bottle vertex develop to signed coordinate axes. Each axis value has a finite "
                + "fiber, so only finitely many points are removed. Around every point, a small chart ball minus "
                + "those points is path connected by the planar complement theorem. An open separation of the "
                + "punctured surface would extend to disjoint closed sets covering the completed surface, "
                + "contradicting its connectedness. The punctured surface is locally path connected, so it is "
                + "path connected."))),
                DescribeRole.Theorem))));
}
