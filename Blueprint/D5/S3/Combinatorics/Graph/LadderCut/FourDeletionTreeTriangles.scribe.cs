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
                "Connectivity supplies the spanning tree. A shortest walk in the tree is a path, and the tree has a unique path between its endpoints. The first step reduces the remaining distance by one."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-tree-triangles-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
