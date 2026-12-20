using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class SphericalDevelopingCoverDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/SphericalDevelopingCover";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The branched spherical development of the eight-octant Klein bottle",
        H("The branched spherical development of the eight-octant Klein bottle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("regular-cover-and-fibers"),
                DeclarationHandle.Create(Owner + ".spherical_development_cover_on_regular_values"),
                H("The development is a twenty-four-sheeted cover away from the signed axes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The completed space glues the compatible signed frames of the spherical octants. Every regular point has exactly twenty-four lifts. Inside a face the signed coordinates give the local inverse. At an open edge the two incident charts reflect the transverse coordinate, and their inverses agree along the arc. These neighborhoods and the closedness of the development give the covering map on the complement of the six signed axes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-branch-fibers"),
                DeclarationHandle.Create(Owner + ".spherical_development_axis_branch_fibers"),
                H("Six axis values have eight lifts each, all of local degree three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The twelve incident quarters at a lifted corner form an open disk after their common apex is filled. The target cap has four quarters. The source and target disk charts preserve the transverse radius, and in their angular coordinates the map triples the angle. The calculation includes the center and every radial seam."))),
                DescribeRole.Theorem))));
}
