using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class BroomInitialDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/BroomInitial";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Connected exact broom hosts of order seven contain an independent triple, and order-eight hosts admit a finite representative cover.",
            "evidence-not-specified-by-formal-manifest"),
        H("Small connected exact broom hosts"),
        Blocks(
            Node("broom-eight-cover", "Cover at order eight", "cover8", DescribeRole.Theorem,
                "The connected covers through order eight extend by checked nonempty attachments. At order eight the list has 83 representatives."),
            Node("broom-independent-three", "An independent triple at order seven", "independent7", DescribeRole.Theorem,
                "All 55 order-seven masks contain three distinct pairwise nonadjacent vertices. The representative isomorphism transfers such a triple to each connected exact host of order seven.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
