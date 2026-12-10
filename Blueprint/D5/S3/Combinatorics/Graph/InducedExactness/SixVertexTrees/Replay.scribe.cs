using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class ReplayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "Checked vertex attachments cover connected exact hosts of the three six-vertex trees.",
            "evidence-not-specified-by-formal-manifest"),
        H("Connected vertex attachments"),
        Blocks(
            Node("restricted-exact", "Exactness in every labeling", "RestrictedExact", DescribeRole.Definition,
                "For every embedding of the six labeled vertices into a host, the induced pullback avoids strict graph inclusion with the pattern in both directions.",
                AssessedProvenance.FromLiterature(Source)),
            Node("connected-covers", "Representative covers", "RepCover", DescribeRole.Definition,
                "A finite list covers an order when every connected exact graph of that order is isomorphic to a simple graph decoded from a listed mask."),
            Node("check-attachment", "Checking one attachment block", "checkAttachment", DescribeRole.Definition,
                "Each row corresponds to a nonempty neighbor mask of the appended vertex. A retained row gives a relabeling to a new representative. A rejected row labels six distinct vertices and certifies a strict comparison in one direction."),
            Node("connected-base-cover", "The one-vertex cover", "rep_cover_one", DescribeRole.Theorem,
                "There is just one simple graph on a one-element vertex set, represented by the empty mask."),
            Node("connected-cover-step", "Extending a cover by attachments", "rep_cover_step", DescribeRole.Theorem,
                "A connected induced prefix is isomorphic to an old representative. Relabeling the prefix and appending its remaining vertex puts the graph in one of the checked rows. Exactness excludes rejection, so a retained row provides the next representative."),
            Node("independence-cover", "Transferring an independent triple", "independentTriple_of_cover", DescribeRole.Theorem,
                "If every listed mask contains three distinct pairwise nonadjacent vertices, their preimages along the representative isomorphism form an independent triple in the original graph.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
