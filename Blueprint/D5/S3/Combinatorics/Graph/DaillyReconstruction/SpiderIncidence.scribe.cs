using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DaillyReconstruction;

internal sealed class SpiderIncidenceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Intervals and center-containing prefixes give the rooted incidence polynomials of a finite "
            + "spider.",
        H("Connected-Induced Incidence on Subdivided Stars"),
        Blocks(
            Paragraph(Text("Let L give the arm lengths. The center has no arm index, and a vertex of index i on arm a is "
                + "at distance i+1 from the center. A connected induced subgraph is determined by its vertex set. "
                + "For a rooted subgraph, the exponent in its incidence monomial is the number of vertices, "
                + "including the root.")),
            Node("vertex", "Spider vertices", "Vertex",
                "The vertex type is the optional dependent sum of the finite arm coordinates. The absent value "
                + "is the center.", DescribeRole.Definition),
            Node("arm", "Arm coordinate", "arm",
                "The indexed vertex is the present value containing the arm and its zero-based index.", DescribeRole.Definition),
            Node("spider", "Spider adjacency", "spider",
                "The center is adjacent to index zero of every nonempty arm. Two arm vertices are adjacent "
                + "exactly when they have the same arm and consecutive indices.", DescribeRole.Definition),
            Node("rooted", "Rooted connected induced sets", "Rooted",
                "The carrier is the subtype of finite vertex sets containing the root and inducing a connected "
                + "graph.", DescribeRole.Definition),
            Node("centered", "Prefix sets", "centered",
                "The set centered(p) contains the center together with the first p(a) vertices on each arm a. "
                + "Each prefix length belongs to Fin(L(a)+1), so the prefix may be empty or the full arm.", DescribeRole.Definition),
            Node("center-in-prefix-set", "Center membership", "center_mem_centered",
                "For every prefix tuple p, the center belongs to centered(p).", DescribeRole.Theorem),
            Node("arm-in-prefix-set", "Arm membership", "arm_mem_centered",
                "For every prefix tuple p and index j on arm a, the vertex at j belongs to centered(p) exactly "
                + "when j.val is strictly less than (p(a)).val.", DescribeRole.Theorem),
            Node("prefix-connectivity", "Connectivity of prefixes", "connected_centered",
                "Every centered(p) induces a connected graph. From any included vertex, the entire path back to "
                + "the center lies in its arm prefix.", DescribeRole.Theorem),
            Node("family-lengths", "The reconstruction family", "daillyLengths",
                "For each natural number m, the three lengths in order are 1, 4, and 20m+7. Including the "
                + "center gives 20m+13 vertices.", DescribeRole.Definition),
            Node("geometric-sum", "Finite geometric sum", "geometricSum",
                "For a semiring element x and natural n, sum x to the powers 0 through n−1. The empty sum is "
                + "zero.", DescribeRole.Definition),
            Node("incidence-polynomial", "Rooted incidence polynomial", "incidencePolynomial",
                "For a finite arm index type and a root r, sum X to the power |U| over all rooted connected "
                + "induced vertex sets U. Its coefficient at order t counts the sets of that order through r.", DescribeRole.Definition),
            Node("arm-incidence", "The two contributions at an arm vertex", "incidencePolynomial_arm",
                "For a finite arm index type with decidable equality and an index i on arm a, put p=i.val+1 and "
                + "h=L(a)−i.val. Write g(n) for the geometric sum at X. The incidence polynomial is X g(p)g(h) + "
                + "X^(p+1)g(h) times the product of g(L(b)+1) over b distinct from a. The first term uses the "
                + "independent ends of an interval through the vertex. The second uses the long enough prefix on "
                + "a and independent prefixes on the other arms.", DescribeRole.Theorem),
            Node("center-incidence", "Incidence at the center", "incidencePolynomial_center",
                "For any finite arm index type, the center polynomial is X times the product of g(L(b)+1) over "
                + "all arms b. Each rooted vertex set has a unique prefix tuple.", DescribeRole.Theorem),
            Node("tip", "Arm tip", "IsTip",
                "The tip predicate holds at an arm index j exactly when j.val+1 equals that arm's length. It is "
                + "false at the center.", DescribeRole.Definition),
            Node("connected-deletion", "Single-vertex deletion", "connected_erase_iff_tip",
                "For a three-arm spider with all lengths positive and any vertex v, the complement of v induces "
                + "a connected graph exactly when v is a tip. Deleting an internal arm vertex separates its outer "
                + "segment. Deleting the center separates the positive arms. Deleting a tip leaves a prefix on "
                + "every arm.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) => Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);
}
