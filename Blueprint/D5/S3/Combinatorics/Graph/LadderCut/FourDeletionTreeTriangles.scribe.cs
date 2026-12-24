using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionTreeTrianglesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionTreeTriangles.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A spanning tree of the auxiliary graph specifies triangles in the four-deletion cut complex.",
        H("First-step triangles"),
        Blocks(
            Node("rank", "fourDeletionVertexRank_injective", "Order on physical vertices", DescribeRole.Theorem,
                "The vertex rank is twice the column index plus the rail indicator, so it determines both coordinates."),
            Node("complex", "fourDeletionTreeTriangleComplex", "Tree triangle subcomplex", DescribeRole.Definition,
                "Include every vertex and edge. For each edge outside the tree, order its endpoints by rank and include the triangle formed by those endpoints and the first tree-path step from the smaller endpoint."),
            Node("inclusion", "fourDeletionTreeTriangleComplex_le", "Inclusion in the cut complex", DescribeRole.Theorem,
                "The tree step is an auxiliary edge and hence its triangle is a cut face. Every pair of vertices also extends to a triangle containing a rung."),
            Node("existence", "exists_fourDeletionTreeTriangleComplex", "Spanning tree and unique triangle step", DescribeRole.Theorem,
                "Connectivity supplies the spanning tree. A shortest walk in the tree is a path, and the tree has a unique path between its endpoints. The first step reduces the remaining distance by one."),
            Node("cardinality", "fourDeletionTreeTriangle_card", "Number of ordered tree triangles", DescribeRole.Theorem,
                "The selected edge is the unique longest edge in its triangle. The unique first tree step gives one triangle for each edge outside the tree. Subtracting the 2n − 1 tree edges from the complete graph's edge count gives choose(2n − 1, 2)."),
            Node("collapse", "fourDeletionTreeTriangleCollapse", "Collapse to the spanning tree", DescribeRole.Definition,
                "Remove a remaining non-tree edge of greatest tree distance with its first-step triangle. In each indexed triangle the indexing edge is strictly longer than the other two edges. A different triangle containing the chosen edge would have a longer indexing edge, which has already been removed. Equal distances may be processed in either order. With no non-tree edges remaining, the complex is the spanning tree and the sequence has no further steps."),
            Node("edge-reduction", "fourDeletionEdgeReduction", "Reduction of ordered edges", DescribeRole.Theorem,
                "In the ordered integer chains, the boundary of the triangle removed at each step contains its free edge with coefficient plus or minus one. Subtracting the other two edge terms expresses the free edge in terms of retained edges modulo tree-triangle boundaries. Iterating expresses each cut-complex edge generator as a tree-supported chain modulo those boundaries."),
            Node("filling", "fourDeletionFilling", "Filling by tree triangles", DescribeRole.Theorem,
                "For either ladder and every spanning tree of its auxiliary graph, each ordered triangle chain has the same boundary as an integer combination of the tree triangles. Edge reduction expresses the boundary as a tree-triangle boundary plus a tree chain. The tree chain has zero boundary because the ordered boundary squares to zero. For each tree edge, summing the boundary over the component of its lower endpoint after deleting that edge gives the negative of its coefficient. Hence all the tree coefficients vanish."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-tree-triangles-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
