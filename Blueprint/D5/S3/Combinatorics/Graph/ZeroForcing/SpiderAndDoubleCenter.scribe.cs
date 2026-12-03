using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SpiderAndDoubleCenterDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spiders and trees with two adjacent centers provide coefficient comparisons at a fixed order and leaf count.",
        H("One-center and two-center trees"),
        Blocks(
            Node("zero-forcing-spider-tree", "The spider is a tree", "spider_isTree",
                "The graph built from one center and any finite family of paths emanating from it is a "
                + "tree. The parent of every noncentral vertex is its unique neighbor closer to the center."),
            Node("zero-forcing-spider-leaves", "Exactly one leaf per positive leg", "spider_leafCount",
                "A spider with p at least two positive-length legs has exactly p degree-one vertices, "
                + "the terminal vertices of the legs."),
            Node("zero-forcing-double-center", "The degree-p coefficient of a two-center tree",
                "exists_double_center",
                "For p at least four and n at least p plus two, there is a tree on n vertices with p "
                + "leaves and exactly 2(p − 2) connected zero forcing sets of size p. The adjacent "
                + "centers carry two and p minus two legs. Both centers belong to every forcing set, and "
                + "a size-p set must select exactly the first vertex on each leg except one at each center. "
                + "Each pair of omissions produces a connected set that forces both omitted legs."))));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
