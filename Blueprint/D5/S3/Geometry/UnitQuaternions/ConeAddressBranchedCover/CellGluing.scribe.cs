using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover;

internal sealed class CellGluingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The literal eight-octant cell gluing has four vertex links and four branched double lifts",
        H("The literal eight-octant cell gluing has four vertex links and four branched double lifts"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein-octant-link"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.link_is_hexagon"),
                H("The four vertex links"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Pair the diagonal, bottom and right sides of every lower face with their upper-face neighbours. Each quotient vertex has a six-edge link. Every face corner and every side of a link is accounted for."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-gluing"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.branch_gluing_unique"),
                H("The four double branchings"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix the sheet names along the four diagonals and three successive horizontal edges of a spanning tree. A branch interchanges the sheets after each meridian. The four parity equations force all remaining edge transitions from two independent bits."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-euler"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.simply_branched_euler"),
                H("The Euler characteristic of the filled gluing"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each vertex the two turns of its six-edge link give one twelve-edge cycle. Exactly one lifted vertex lies above each base vertex, while each open edge and face has two lifts. The alternating cell count is four minus twenty-four plus sixteen."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-nonorientable"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.simply_branched_nonorientable"),
                H("Nonorientability of the four double lifts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An orientation of the lifted faces must induce opposite directions on every glued edge. Sheet renaming preserves this condition. Each of the four normalized gluings has a closed chain of edges on one sheet that reverses the orientation of its initial face."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-cone-angle"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.octant_cone_angle"),
                H("The angle at every lifted cone"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A corner at a filled vertex is specified by a position in its six-edge base link and a sheet. The twelve right angles of those octants sum to six pi."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein-branched-curvature"),
                DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/ConeAddressBranchedCover/CellGluing.octant_curvature"),
                H("Spherical excess and vertex deficits of the lifted octants"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sixteen faces each contribute spherical excess pi over two. The four filled vertices each contribute deficit minus four pi. Their sum is minus eight pi, twice pi times the alternating count of cells."))),
                DescribeRole.Theorem))));
}
