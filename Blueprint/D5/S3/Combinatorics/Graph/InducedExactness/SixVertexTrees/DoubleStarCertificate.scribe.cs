using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class DoubleStarCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/DoubleStarCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module,
            "There is no connected restricted-exact double-star host of order eleven."),
        H("Connected double-star hosts at order eleven"),
        Blocks(
            Node("double-star-connected-eleven-claim", "An exact connected double-star host of order eleven", "claim", DescribeRole.Definition,
                "There exists a connected graph on eleven vertices satisfying RestrictedExact for the six-vertex double star."),
            Node("double-star-connected-eleven-excluded", "Exclusion at order eleven", "result", DescribeRole.Theorem,
                "From orders six through ten, the connected covers have 28, 34, 11, 4 and 2 representatives. Each of the 2,046 nonempty attachments from the order-ten cover gives a strict comparison on six vertices. The order-eleven cover is empty.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
