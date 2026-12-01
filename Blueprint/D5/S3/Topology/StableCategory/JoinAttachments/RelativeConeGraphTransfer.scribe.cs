using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeGraphTransferDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeGraphTransfer";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An asymmetric graph criterion for relative cone covers",
        H("An asymmetric graph criterion for relative cone covers"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-asymmetric-graph-transfer"),
            DeclarationHandle.Create($"{Module}.two_cover_of_relative_cone_graph_transfer"),
            H("One categorical old colour and a graph factor for the other give a stable two-cover"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(
                "Give an exterior label the graph colour whenever its support contains an old vertex of that colour. "
                + "Move labels to such vertices in increasing carrier size. "
                + "The other colour contracts by the inherited categorical-colour construction, "
                + "and graph absorption supplies a common ordinary subdivision."))),
            DescribeRole.Theorem))));
}
