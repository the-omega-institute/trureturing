using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class CubeSphereWedgeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/CubeSphereWedge";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(
            Module,
            "Based maps and homotopies for wedges of square quotients.",
            "cube-sphere-wedge",
            []),
        H("Based postcomposition"),
        Blocks(
            Node("postcompose", "postcompose", "Action on the second homotopy group",
                "Postcomposition preserves relative homotopies of square loops and commutes " +
                "pointwise with concatenation along a coordinate.",
                DescribeRole.Definition))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
