using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class BroomCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module,
            "There is no connected restricted-exact broom host of order eleven."),
        H("Connected broom hosts at order eleven"),
        Blocks(
            Node("broom-connected-eleven-claim", "An exact connected broom host of order eleven", "claim", DescribeRole.Definition,
                "There exists a connected graph on eleven vertices satisfying RestrictedExact for the six-vertex broom."),
            Node("broom-connected-eleven-excluded", "Exclusion at order eleven", "result", DescribeRole.Theorem,
                "The order-nine cover extends to five representatives at order ten. Each of the 5,115 nonempty attachments from the order-ten cover gives a strict comparison on six vertices. The order-eleven cover is empty.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
