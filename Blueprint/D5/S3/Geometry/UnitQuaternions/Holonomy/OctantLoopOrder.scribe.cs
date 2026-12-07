using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class OctantLoopOrderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The final tangent rotation distinguishes two orders of octant loops after a short appended reference.",
        H("Distinguishing the order of two octant loops"),
        Blocks(Describe.Lean(
            DescribeId.Create("shortest-references"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/Holonomy/OctantLoopOrder.shortest_references"),
            H("Shortest reference in the two-axis and three-axis models"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let X, Y and Z be the positive quarter turns about the first, second and third tangent axes. "
                    + "Compare XY and YX up to conjugacy by an orthogonal integer matrix of determinant one. "
                    + "Matrices act on column vectors. An appended reference multiplies on the left in the same unknown frame as the program. "
                    + "The reading is the conjugacy class of the final product.")),
                Paragraph(Text(
                    "With no reference or with one of X, its inverse, Y or its inverse, the two products "
                    + "are conjugate. The two-letter reference X inverse times Y inverse gives the identity "
                    + "for YX. For XY it gives the order-three matrix with rows (0, -1, 0), (0, 0, 1) and (-1, 0, 0). "
                    + "Thus the minimum length with the two axes is two. When Z is available, Z(XY) has trace minus one "
                    + "and Z(YX) has trace one. The minimum length with the third axis is one."))),
            DescribeRole.Theorem)),
        []));
}
