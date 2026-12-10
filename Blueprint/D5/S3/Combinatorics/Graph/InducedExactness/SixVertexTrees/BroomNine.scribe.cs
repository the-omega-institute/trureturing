using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class BroomNineDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomNine";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "The order-nine connected exact broom hosts admit a finite representative cover.",
            "evidence-not-specified-by-formal-manifest"),
        H("Connected exact broom hosts of order nine"),
        Blocks(
            Node("broom-nine-cover", "Cover at order nine", "cover9", DescribeRole.Theorem,
                "The 83 order-eight representatives yield 21,165 nonempty attachments. Checked relabelings and strict comparisons give 29 representatives at order nine.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
