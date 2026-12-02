using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeEdgeLinkCoverDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeEdgeLinkCover";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative cone covers from conical edge links",
        H("Relative cone covers from conical edge links"),
        Blocks(
            Theorem("relative-cone-edge-link-cover", "two_cover_of_conical_edge_links",
                "Conical red links on blue edges give a stable categorical two-cover",
                "Assign an exterior label to red exactly when its old support contains a blue edge. "
                + "Enlarge its support by that edge's red anchor, then move it into the old red graph. "
                + "Compress the blue labels to paths joining the old blue graph to the apex."))));

    private static DocumentBlock Theorem(string id, string declaration, string title,
        string explanation) => Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026relativeconecovers")),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
