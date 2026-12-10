using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class BroomCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Connected exact hosts for the broom have order at most ten.",
            "evidence-not-specified-by-formal-manifest"),
        H("The connected bound for the broom"),
        Blocks(
            Node("broom-connected-eleven-claim", "An exact connected broom host of order eleven", "claim", DescribeRole.Definition,
                "The graph has eleven vertices and is exact for the six-vertex broom."),
            Node("broom-connected-eleven-excluded", "Exclusion at order eleven", "result", DescribeRole.Theorem,
                "The order-nine cover extends to five representatives at order ten. Each of the 5,115 nonempty attachments from the order-ten cover gives a strict comparison on six vertices. The order-eleven cover is empty.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
