using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class SpiderCertificateDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/SpiderCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module,
            "There is no connected restricted-exact host of order eight for the spider with legs of lengths three, one and one."),
        H("Connected spider hosts at order eight"),
        Blocks(
            Node("spider-connected-eight-claim", "An exact connected spider host of order eight", "claim", DescribeRole.Definition,
                "There exists a connected graph on eight vertices satisfying RestrictedExact for the spider with legs of lengths three, one and one."),
            Node("spider-connected-eight-excluded", "Exclusion at order eight", "result", DescribeRole.Theorem,
                "The successive connected covers have seventeen representatives at order six and five at order seven. Each of the 635 nonempty attachments from the order-seven cover gives a strict comparison on six vertices. The order-eight cover is therefore empty.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
