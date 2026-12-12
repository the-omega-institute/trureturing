using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class OrientedTetrahedronBoundaryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(Module, "An explicit chart for the ordered tetrahedron boundary.",
            "oriented-tetrahedron-boundary", []),
        H("The ordered tetrahedron boundary"),
        Blocks(
            Node("chart", "chart", "The boundary chart",
                "Use the ordered triangle as a parameter disk. When its minimum coordinate is at least one sixth, " +
                "double the three coordinates and subtract one third to reach the face opposite vertex zero. " +
                "In the outer region the minimum determines the weight of vertex zero, and the normalized " +
                "residual coordinates determine the point on the rim of the opposite face. The quotient of the " +
                "parameter disk is homeomorphic to the actual simplicial boundary.",
                DescribeRole.Definition),
            Node("chart-base", "chart_base", "The marked vertex",
                "The collapsed square boundary maps to vertex zero in the original ambient coordinates.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
