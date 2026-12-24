using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class HeightFibersDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/HeightFibers.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every integer point of the dilation belongs to exactly one height fiber.",
        H("Integer dilates and their height fibers"),
        Blocks(
            Node("equiv", "Decomposition into height fibers", "latticeHeightEquiv", DescribeRole.Definition,
                "Take a nonnegative integer dilation factor and any common bound at least as large as the floored scaled capacities of the active edges. Every block meets an active edge, so each block height is at most this bound. The equivalence sends a lattice point to its height tuple and its individual block compositions. The inverse concatenates the block compositions. The edge condition is the sum of the endpoint heights compared with the floored scaled capacity."),
            Node("weight", "Stars and bars on a bounded height", "card_heightFiber", DescribeRole.Theorem,
                "At positive block size a, the fiber at height s has cardinality binomial(s+a−1,a−1). Each coordinate of a nonnegative composition of s is at most s, so the common bound never removes an element of this fiber."),
            Node("count", "Weighted height count", "card_dilate_eq_heightSum", DescribeRole.Theorem,
                "Sum over the admissible heights and take the product of the block fiber cardinalities for each tuple. This counts the actual integer points of the real dilation, including the origin at dilation zero.")),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation"))]));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-heightfibers-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
