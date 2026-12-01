using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class K338MetricDimensionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/Distances/K338MetricDimension";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/fostergreenwooduhl2025middlecone");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The direct product of complete graphs of orders 3, 3 and 8 has metric dimension 16.",
        H("Metric dimension of the direct product K₃ × K₃ × K₈"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("direct-product-graph"),
                DeclarationHandle.Create(Module + ".graph"),
                H("Direct product adjacency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A vertex has two coordinates in a three-element set and a third in an "
                    + "n-element set. Two vertices are adjacent exactly when they differ in all "
                    + "three coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("metric-dimension"),
                DeclarationHandle.Create(Module + ".metricDimension"),
                H("Metric dimension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A finite set resolves the graph if for any two distinct vertices some "
                    + "landmark in the set gives different shortest-path distances. The "
                    + "metric dimension is the minimum attainable cardinality. Lean takes "
                    + "the infimum in the natural numbers."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("metric-dimension-sixteen"),
                DeclarationHandle.Create(Module + ".metric_dimension_eq_sixteen"),
                H("Exact metric dimension"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Distinct vertices are at distance one when they differ in all "
                        + "coordinates and at distance two otherwise. In the latter case "
                        + "choose an intermediate vertex whose coordinate values avoid the "
                        + "two given values at each position.")),
                    Paragraph(Text(
                        "Partition the landmarks by their third coordinate. An external "
                        + "cross center is a grid cell outside a fiber's projected landmarks "
                        + "whose row and column together cover them. Two different fibers "
                        + "sharing such a center give indistinguishable vertices above it. "
                        + "Any collection of at most two grid cells admits an external "
                        + "center, so the union of two distinct fiber projections has at "
                        + "least three cells.")),
                    Paragraph(Text(
                        "A resolving set with at most fifteen landmarks then has one "
                        + "singleton fiber and seven two-landmark fibers. An empty fiber "
                        + "would force at least three landmarks in every other fiber. If "
                        + "the singleton projects to o, each double fiber has an external "
                        + "center among o and the four cells differing from o in both "
                        + "coordinates. This is a finite three-by-three grid calculation "
                        + "using compatibility with the singleton. Two double fibers must "
                        + "therefore share a center.")),
                    Paragraph(Text(
                        "The published construction has two landmarks in a single row in "
                        + "each fiber. A nonlandmark's distances identify its row by which "
                        + "fibers give two distances of two. A fiber outside that row and "
                        + "outside the two tested vertices' fibers distinguishes their "
                        + "columns. If two nonlandmarks in the same row and column have "
                        + "identical profiles, distinct fibers would have to omit that "
                        + "same column in the same row. The table uses distinct omitted "
                        + "columns within each row."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("foster-greenwood-uhl-2025-k338-metric-dimension"),
                    ResolutionKind.Proved)))));
}
