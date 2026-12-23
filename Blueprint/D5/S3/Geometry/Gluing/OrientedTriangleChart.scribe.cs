using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class OrientedTriangleChartDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/OrientedTriangleChart";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(Module, "Ordered square charts for the triangle quotient.", "oriented-triangle-chart", []),
        H("Ordered square charts for the triangle quotient"),
        Blocks(
            Node("square-face", "squareFace", "The ordered triangle chart",
                "In the two displayed barycentric coordinates the diagonal divides the " +
                "formula into affine pieces, each with determinant one half. The inverse adds " +
                "the smaller barycentric coordinate to each coordinate.",
                DescribeRole.Definition),
            Node("square-boundary", "squareFace_boundary", "The three original edges",
                "A barycentric coordinate vanishes precisely when the square parameter lies " +
                "on the square boundary.",
                DescribeRole.Theorem),
            Node("square-sphere", "squareSphere", "The based sphere comparison",
                "The pair homeomorphism descends to the boundary quotient and composes with " +
                "the existing sphere coordinates.",
                DescribeRole.Definition),
            Node("exact-value", "squareSphere_apply", "Evaluation through the quotient",
                "Evaluation at a square quotient class is evaluation of the original triangle " +
                "chart at the corresponding ambient point.",
                DescribeRole.Theorem),
            Node("basepoint", "squareSphere_base", "The collapsed boundary",
                "The homeomorphism sends the square basepoint to the designated triangle " +
                "sphere basepoint.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
