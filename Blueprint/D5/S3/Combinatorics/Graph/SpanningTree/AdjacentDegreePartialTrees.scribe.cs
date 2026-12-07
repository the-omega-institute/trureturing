using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningTree;

internal sealed class AdjacentDegreePartialTreesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreePartialTrees.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maximizing the number of vertices and then minimizing the leaf count constrains the boundary and the leaves.",
        H("Extremal partial trees"),
        Blocks(
            Node("isboundedtreeon", "IsBoundedTreeOn", "Admissible partial trees",
                "On a finite set X of vertices of G, the partial tree is a tree on X with edges in the induced "
                + "graph and adjacent tree-degree sums at most k + 2.",
                DescribeRole.Definition),
            Node("exists-extremal-tree", "exists_extremal_tree", "Choosing a partial tree",
                "On a nonempty finite vertex set at least a singleton tree is possible. Maximize the order of "
                + "an admissible partial tree and among those of maximum order minimize the leaf count.",
                DescribeRole.Theorem),
            Node("extremal-path-endpoints", "extremal_path_endpoints", "The path case",
                "When a maximum-order partial tree has maximum degree at most two and a boundary edge to the "
                + "ambient graph, its path endpoints have ambient degree sum at most the order of the partial "
                + "tree minus one under the stated size conditions.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
