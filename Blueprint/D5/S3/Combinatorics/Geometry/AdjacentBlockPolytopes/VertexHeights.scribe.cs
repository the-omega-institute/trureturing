using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class VertexHeightsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexHeights.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vertices are precisely single-coordinate lifts of height vertices.",
        H("Vertices of adjacent block polytopes"),
        Blocks(
            Node("height-directions", "Directions at a height vertex", "height_extreme_iff",
                "A height vector is a vertex exactly when it is feasible and every direction fixing the zero heights and the tight edge sums vanishes. Finite slack permits a step in both directions for any vector satisfying these equalities."),
            Node("sparse-lift", "Extreme points and block sums", "extreme_scaled_iff",
                "In any nonnegative dilation, two positive coordinates in the same block admit a transfer in both directions. A vertex consequently has at most one positive coordinate per block. Placing each height in a chosen coordinate gives all vertices over the extreme heights.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/RetainedEdges"))]));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-vertexheights-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
