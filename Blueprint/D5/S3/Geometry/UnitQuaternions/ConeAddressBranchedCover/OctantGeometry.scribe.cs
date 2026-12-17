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
                DescribeId.Create("klein-branched-link-cycle"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/OctantGeometry.full_lift_link_cycle"),
                H("The twelve-corner link at a lifted vertex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At a chosen vertex the twelve pairs of a base corner and a sheet form one cycle exactly when the six edge labels around the vertex have odd parity. The equivalence with integers modulo twelve sends zero to the first corner of the first sheet and addition by one to the next glued corner. The first six moves return to the starting base corner and exchange sheets. A second turn closes the lifted link. With even parity the first turn already closes on the original sheet, so no rooted twelve-cycle can enumerate all the pairs.")),
                    Paragraph(Text("For right-angled unit spherical octants, these twelve corners give cone angle six pi. When all four vertices branch, the sixteen faces each contribute spherical excess pi over two and the four cone points each contribute deficit minus four pi. The total is minus eight pi, twice pi times the alternating count of cells."))),
                DescribeRole.Theorem))));
}
