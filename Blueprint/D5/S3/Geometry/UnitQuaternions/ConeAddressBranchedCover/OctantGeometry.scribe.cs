using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class OctantGeometryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Orientations and curvature of the four simply branched octant double covers",
        H("Orientations and curvature of the branched octant double covers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein-branched-nonorientable"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.simply_branched_nonorientable"),
                H("Nonorientability of the four double lifts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An orientation of the lifted faces must induce opposite directions on every glued edge. Sheet renaming preserves this condition. Each of the four normalized gluings has a closed chain of edges on one sheet that reverses the orientation of its initial face."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-cone-angle"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_cone_angle"),
                H("The angle at every lifted cone"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A corner at a filled vertex is specified by a position in its six-edge base link and a sheet. The twelve right angles of those octants sum to six pi."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-curvature"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.octant_curvature"),
                H("Spherical excess and vertex deficits of the lifted octants"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sixteen faces each contribute spherical excess pi over two. The four filled vertices each contribute deficit minus four pi. Their sum is minus eight pi, twice pi times the alternating count of cells."))),
                DescribeRole.Theorem))));
}
