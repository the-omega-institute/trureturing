using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class TightHeightsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The tight retained equations control the integrality of extreme heights.",
        H("Tight components and odd cycles"),
        Blocks(
            Node("component", "Alternation on positive tight components", "no_signed_tight_component",
                "Assign opposite signs across tight edges of selected components and zero off those components. If their heights are positive, the resulting nonzero direction preserves all active equalities and permits a small step in both directions."),
            Node("nonintegral", "The odd-cycle obstruction", "all_tight_odd_of_nonintegral",
                "With integral bounds, tight edges connect heights of the same integral status. The nonintegral heights are positive and permit alternating signs whenever there is a missing tight edge or the cycle length is even."),
            Node("odd-vertex", "Feasible odd all-tight solution", "all_tight_odd_extreme",
                "An alternating direction around an odd cycle equals its own negative and hence vanishes. The feasible all-tight solution is an extreme height vector."),
            Node("parity", "Doubled heights and parity", "all_tight_odd_parity",
                "Modulo integers, successive heights are negatives of one another. An odd traversal makes twice each height integral. These doubled heights have the same parity and sum to the total capacity, so that total determines their parity.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights"))]));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-tightheights-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
