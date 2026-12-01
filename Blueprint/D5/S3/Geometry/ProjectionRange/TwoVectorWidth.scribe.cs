using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProjectionRange;

internal sealed class TwoVectorWidthDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For two vectors u and v, the least attainable maximum projected length w equals their parallelogram area A divided by the longer diagonal length L=max(‖u+v‖,‖u−v‖). When both inputs are zero, w=0.",
        H("Which hyperplane hides two discrepancies best?"),
        Blocks(Describe.Lean(
            DescribeId.Create("two-vector-width"),
            DeclarationHandle.Create("D5/S3/Geometry/ProjectionRange/TwoVectorWidth.two_vector_width"),
            H("Least attainable error and a minimizing normal"),
            StatementSource.FromAuthor(Disp(Seq(F.Id("w"), Eq, F.Id("A"), Slash, F.Id("L")))),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("For vectors u and v in a real inner-product space let Pₙ be orthogonal projection onto the perpendicular of the line spanned by n. "
                    + "Let A=√(‖u‖²‖v‖²−⟪u,v⟫²) be their parallelogram area and L=max(‖u+v‖,‖u−v‖). The least attainable value w of max(‖Pₙu‖,‖Pₙv‖) equals A/L. "
                    + "An optimal normal is u+v when its length is at least that of u−v, and u−v otherwise. If u=v=0 the error is zero for every normal. The zero normal always gives the identity projection.")),
                Paragraph(Text("To see the lower bound, choose the sign of v so that u and the signed vector lie on opposite sides of the observing hyperplane, allowing points on its boundary. "
                    + "A convex combination of the endpoints then lies on the hyperplane. Its norm is bounded by the larger projected endpoint norm. If A is positive, the distance from the origin to the line through the signed endpoints equals A divided by their separation. "
                    + "Their separation is at most L. If A is zero, nonnegativity already gives the lower bound.")),
                Paragraph(Text("Projection perpendicular to u−v sends both endpoints to the same point. Projection perpendicular to u+v sends them to opposite points. "
                    + "In both cases the common projected length multiplied by the length of the discarded diagonal is A. Choosing the longer diagonal attains the minimum. "
                    + "For two perpendicular unit vectors the error is 1/√2. For collinear vectors one can discard their line and obtain zero."))),
            DescribeRole.Theorem))));
}
