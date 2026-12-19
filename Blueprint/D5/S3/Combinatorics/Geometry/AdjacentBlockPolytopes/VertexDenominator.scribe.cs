using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes;

internal sealed class VertexDenominatorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/VertexDenominator.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/jiangyangzhong2026blockpolytopes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Retained capacities determine the exact denominator and the ordinary lattice Gorenstein class.",
        H("Vertex denominator and lattice Gorensteinness"),
        Blocks(
            Node("hull", "Lattice convex hull", "latticeAt_iff_convexHull",
                "A dilation is the convex hull of finitely many integer points exactly when every extreme point has integral coordinates. Boundedness makes the integral extreme set finite."),
            Node("denominator", "Exact denominator", "latticeAt_iff_denominator_dvd",
                "A positive integer dilation has integral vertices exactly when its scale is a multiple of the denominator. The denominator is the least common multiple of the retained rational denominators. It doubles when all cyclic edges are retained, the number of blocks is odd, the all-tight scaled heights are feasible, and the total scaled capacity is odd. The bound on every retained edge is attained at an extreme point of its exposed face."),
            Node("gorenstein", "Ordinary lattice Gorenstein classification", "latticeGorenstein_iff",
                "A polytope is lattice Gorenstein exactly when all retained capacities equal a positive divisor of twice the block size plus one and the retained graph avoids the full odd cycle. For a full odd cycle and this constant capacity, half that capacity in every block is a feasible nonintegral vertex height.")),
        [DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/TightHeights")),
         DocumentEdge.Dependency.Create(GidRef.Create(
            "D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/IntegerTranslation"))]));

    private static DocumentBlock Node(string id, string title, string name, string prose) =>
        Describe.Lean(DescribeId.Create("adjacent-block-vertexdenominator-" + id),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
