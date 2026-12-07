using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningTree;

internal sealed class AdjacentDegreeExtensionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeExtension.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A partial tree with no admissible one-vertex extension constrains the outside vertex's old neighbors.",
        H("One-vertex augmentation"),
        Blocks(
            Node("adjacentdegreebound", "AdjacentDegreeBound", "The edge degree bound",
                "For each edge of T, the sum of the degrees of its two endpoints in T is at most k + 2.",
                DescribeRole.Definition),
            Node("attach-forces-tight", "attach_forces_tight", "Every old neighbor has a tight edge",
                "Suppose no tree on the old vertices and the outside vertex satisfies the edge bound "
                + "in the ambient graph. If the outside vertex is adjacent in that graph to an old "
                + "vertex s, then s has a tree neighbor u with tree-degree sum k + 2. Attaching at s "
                + "would otherwise preserve the edge bound.",
                DescribeRole.Theorem),
            Node("mul-card-neighbors-le-of-no-extension", "mul_card_neighbors_le_of_no_extension", "The old-neighbor bound",
                "If the tree has p vertices, maximum degree at most k, and no permitted extension in the graph "
                + "on its vertices and one new vertex, then k times the number of old neighbors of the new "
                + "vertex is at most p − 1. Hall's theorem matches the low-degree old neighbors to distinct "
                + "tight neighbors.",
                DescribeRole.Theorem),
            Node("star-move-leaf", "star_move_leaf", "Rerouting a leaf of a saturated star",
                "In a star of order k + 2, with k at least two, remove the edge from the center to one leaf "
                + "and join that leaf to a second leaf. The result is a tree with the edge degree bound and "
                + "fewer leaves.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
