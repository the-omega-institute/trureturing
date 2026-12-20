using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class RetainedEdgesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Neighboring capacities determine which adjacent block-sum inequalities can be dropped.",
        H("Retained edges of adjacent block polytopes"),
        Blocks(
            Node("polytope", "The real adjacent block polytope", "polytope", DescribeRole.Definition,
                "There are m ordered blocks of a real coordinates each. The path uses m at least two and omits the wraparound edge. The cycle uses m at least three and includes it. The set consists of coordinatewise nonnegative points whose sum over the two endpoint blocks of each active edge e is at most the positive real capacity b(e)."),
            Node("retained", "The local retention test", "Retained", DescribeRole.Definition,
                "A terminal path edge is retained. An active edge e with both neighbors is retained exactly when b(e) is strictly smaller than the sum of its two neighboring capacities."),
            Node("reduction", "Simultaneous removal of discarded inequalities", "mem_polytope_iff_retained",
                DescribeRole.Theorem,
                "With positive capacities, a discarded edge is strictly larger than either neighbor. Its two neighbors are retained and their bounds imply its bound by nonnegativity. The real polytope is therefore the intersection of the coordinate halfspaces and the retained edge halfspaces."),
            Node("witness", "Strict witness on a retained edge", "retained_iff_strict_edge_point",
                DescribeRole.Theorem,
                "With a positive block size and positive capacities, an active edge is retained exactly when a point with positive coordinates reaches its bound and satisfies every other original edge bound strictly. Split the edge capacity into two positive heights below the respective neighboring capacities whenever those neighbors exist. Choose every other height small enough to preserve slack. Divide each block height equally among its coordinates."),
            Node("deletion", "Exact redundancy", "edge_redundant_iff", DescribeRole.Theorem,
                "For a positive block size and positive capacities, omitting an active edge leaves the same real set exactly when that edge is discarded. A strict witness on a retained edge belongs to an open subset defined by the remaining constraints, while it lies on the boundary of the original polytope."),
            Node("minimum", "A minimum capacity is retained", "exists_retained_minimum",
                DescribeRole.Theorem,
                "Among the active edges with positive capacities, some retained edge has minimum capacity. A discarded edge strictly exceeds each neighbor."),
            Node("interior", "Interior of a positive dilation", "mem_interior_scaled_iff",
                DescribeRole.Theorem,
                "For each positive real dilation factor, ambient interior means strict positivity of every coordinate and strict slack at every retained edge with its scaled capacity. The nonnegative closed inequality description also holds at zero dilation because the retained edges cover all blocks.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AlternatingAdjacentSumGorenstein"))]));

    private static DocumentBlock Node(string id, string title, string name, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-edges-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
