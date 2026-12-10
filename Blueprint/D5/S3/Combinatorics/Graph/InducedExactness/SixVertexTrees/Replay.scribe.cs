using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.InducedExactness.SixVertexTrees;

internal sealed class ReplayDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/InducedExactness/SixVertexTrees/Replay";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/TriangleFreeGraphs/carotuzazarb2026exactness");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        Header(Module,
            "Checked vertex attachments cover connected exact hosts of the three six-vertex trees."),
        H("Connected vertex attachments"),
        Blocks(
            Node("restricted-exact", "Exactness in every labeling", "RestrictedExact", DescribeRole.Definition,
                "For every embedding of the six labeled vertices into a host, the induced pullback avoids strict graph inclusion with the pattern in both directions. This test is vacuous below order six. The paper’s Exact predicate also requires at least six vertices.",
                AssessedProvenance.FromLiterature(Source)),
            Node("connected-covers", "Representative covers", "RepCover", DescribeRole.Definition,
                "Every connected graph of the specified order satisfying RestrictedExact is isomorphic to a graph decoded from a listed mask. The defining implication runs from graph eligibility to representation in the list."),
            Node("check-attachment", "Checking one attachment block", "checkAttachment", DescribeRole.Definition,
                "At order n a block contains one row for each nonempty neighbor mask on the n minus one old vertices, in increasing mask order. Each row corresponds to appending the new vertex with those neighbors. A retained row gives a relabeling to a new representative. A rejected row labels six distinct vertices and certifies a strict comparison in one direction."),
            Node("connected-base-cover", "The one-vertex cover", "rep_cover_one", DescribeRole.Theorem,
                "For every pattern, the list containing only the zero adjacency mask covers all connected graphs of order one satisfying RestrictedExact."),
            Node("connected-cover-step", "Extending a cover by attachments", "rep_cover_step", DescribeRole.Theorem,
                "Let n be positive and let the parent list cover the restricted-exact connected graphs of order n. Each parent mask must be less than 2 to the power n(n − 1)/2. The blocks are paired with the parent masks in order, with one successful check per parent against the same target list. A connected induced prefix gives a parent representative. The checked attachment covers the last vertex, and restricted exactness rules out a rejecting row. Thus the target list covers order n plus one."),
            Node("independence-cover", "Transferring an independent triple", "independentTriple_of_cover", DescribeRole.Theorem,
                "Suppose a list covers the connected graphs of order n satisfying RestrictedExact for the pattern, and the independent-triple check succeeds on every listed mask. Every such graph has three distinct pairwise nonadjacent vertices, obtained by taking preimages under the representative isomorphism.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        DescribeRole role, string prose, AssessedProvenance? provenance = null) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Module + "." + declaration), H(title),
        StatementSource.WithoutFormula(), provenance ?? AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
