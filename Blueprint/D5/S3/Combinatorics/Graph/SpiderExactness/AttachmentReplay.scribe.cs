using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpiderExactness;

internal sealed class SpiderExactAttachmentReplayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/SpiderExactness/AttachmentReplay";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Checked vertex attachments extend representative covers for connected exact spider hosts.",
            "evidence-not-specified-by-formal-manifest"),
        H("Vertex attachments in connected exact spider hosts"),
        Blocks(
            Node("attachment-path-check", "Four-vertex path check", "checkPath", DescribeRole.Definition,
                "The check accepts when the list gives four distinct vertices of the six-vertex graph encoded " +
                "by the mask and every edge among them joins consecutive vertices in the listed order."),
            Node("attachment-block-check", "Vertex attachment check", "checkAttachment", DescribeRole.Definition,
                "For a parent graph on n minus one vertices, the check requires one row for each nonempty " +
                "set of neighbours of the new vertex in increasing mask order. Each decoded row must have " +
                "the prescribed format and verify either an isomorphism to a listed target or a labeling of " +
                "six induced vertices whose edge set is strictly comparable with the spider's edge set."),
            Node("attachment-spider-graph", "The six-vertex spider", "spiderGraph", DescribeRole.Definition,
                "On vertices 0 through 5, the edges are 01, 12, 03, 34 and 05, forming legs of lengths 2, 2 and 1."),
            Node("attachment-exact-host", "Exactness for the spider", "Exact", DescribeRole.Definition,
                "For every injective labeling of six host vertices, the induced edge set avoids strict " +
                "inclusion with the labeled spider's edge set in either direction."),
            Node("attachment-representative-cover", "Cover by graph representatives", "RepCover", DescribeRole.Definition,
                "Every connected exact host on n vertices is isomorphic to a graph encoded by a mask in the list."),
            Node("attachment-cover-one", "Cover at order one", "rep_cover_one", DescribeRole.Theorem,
                "The list containing only the zero edge mask covers all connected exact hosts on one vertex."),
            Node("attachment-cover-step", "Extending a representative cover", "rep_cover_step", DescribeRole.Theorem,
                "For positive n, suppose a list of valid n-vertex masks covers the connected exact hosts of order n. " +
                "If each parent in the list has a corresponding block that passes the attachment check against " +
                "the next list, then the next list covers the connected exact hosts of order n plus one."),
            Node("attachment-cover-path", "Four-vertex path witnesses from a cover",
                "exists_comap_le_pathGraph_of_cover", DescribeRole.Theorem,
                "Given a representative cover at order six and an equally long list of witnesses, if each paired " +
                "mask and witness passes the path check, every connected exact host on six vertices has four " +
                "vertices that can be labeled so their induced graph is a spanning subgraph of the four-vertex path.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
