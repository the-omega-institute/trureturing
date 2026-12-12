using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class OrientedTetrahedronBoundaryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Gluing/OrientedTetrahedronBoundary";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        DefinitionDsl.GeneralHeader(Module, "The signed face classes of the actual ordered tetrahedron attachment.",
            "oriented-tetrahedron-boundary", []),
        H("The signed tetrahedron attachment"),
        Blocks(
            Node("attachment-bands", "attachmentBand", "The four actual bands",
                "Restrict the straightened attaching loop to the four strips between consecutive cuts. " +
                "Their supported faces have deletion indices 2, 3, 0 and 1 from left to right.",
                DescribeRole.Definition),
            Node("attachment-band-homotopy", "attachmentBandHomotopy", "Decomposition along constant cuts",
                "The actual attaching map deforms relative to the square rim to the concatenation of " +
                "the four restrictions, reparametrized onto equal-width strips.",
                DescribeRole.Definition),
            Node("attachment-class", "attachment_class", "The alternating product of ordered face classes",
                "For a based loop evaluating pointwise as the actual attaching map in the ordered boundary chart, " +
                "with the target homeomorphism satisfying the chart-evaluation law, its class is the product " +
                "of the face classes in deletion order 0, 1, 2 and 3, with factors 1 and 3 inverted. " +
                "A collapsed face contributes the identity class.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(
        string id, string declaration, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
