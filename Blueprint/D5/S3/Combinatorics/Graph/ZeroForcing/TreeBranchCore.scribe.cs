using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class TreeBranchCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ZeroForcing/TreeBranchCore.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Branch vertices and the paths joining them constrain the connected zero forcing sets of a tree.",
        H("The branch core of a finite tree"),
        Blocks(
            Node("tree-branch-vertex-mandatory", "Mandatory branch vertices",
                "branch_mem_connected_forcing",
                "In an acyclic graph, a vertex with three pairwise distinct neighbors belongs to every "
                + "connected zero forcing set. Deleting the vertex separates the three neighbors. A "
                + "connected initial set missing that vertex can meet at most one of these components. "
                + "The first force into either of the other two would face two white neighbors."),
            Node("tree-leaf-neighbor-cardinality", "Degree one and a unique neighbor",
                "leaf_iff_unique_neighbor",
                "The neighbor set of a vertex has cardinality one exactly when there is a unique "
                + "adjacent vertex."),
            Node("tree-branch-core-prefix-bound", "A low coefficient or a bound on the total",
                "tree_coefficient_or_prefix_bound",
                "For a finite tree of order n with p at least three leaves, either its degree-p "
                + "coefficient is p or its total number of connected zero forcing sets is at most "
                + "the product of p positive integer factors whose sum is at most n + p − 2. "
                + "Every forcing set contains the core spanned by the branch vertices. Each component "
                + "outside the core attaches at a unique edge and is a path, with one leaf at the "
                + "far end. The connected vertex sets containing the core are determined by the "
                + "lengths of their prefixes on these paths. A singleton core gives a spider."))));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
