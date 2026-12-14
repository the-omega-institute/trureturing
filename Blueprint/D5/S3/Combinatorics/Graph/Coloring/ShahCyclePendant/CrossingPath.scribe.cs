using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class CrossingPathDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary edge counts and a degree bound for a crossing with no alternating path on seven vertices.",
        H("The alternating path bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shah-complementary-crossing-count"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingPath.crossingEdges_add_compl_eq"),
                H("Complementary crossing edge counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Between disjoint finite vertex sets A and B, each pair contributes one edge " +
                    "to the graph or its complement. Counting complement edges from B to A gives " +
                    "the same count as from A to B, so the two counts sum to |A||B|."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shah-crossing-path-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingPath.crossingEdges_add_six_le_of_no_path"),
                H("Bound for a crossing without a seven-vertex path"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let A and B be the two sides of a crossing, with at least two vertices in A and at least three " +
                    "in B. If there is no alternating seven-vertex path with four distinct vertices in B and " +
                    "three distinct vertices in A, the number of adjacent pairs in A × B plus six is at most " +
                    "three times the size of A plus twice the size of B. For disjoint sides the path has seven " +
                    "distinct vertices. Only distinctness within each side is needed for the pair count.")),
                    Paragraph(Text(
                        "If every vertex in A has at least four neighbors in B and every vertex in B has at least " +
                        "three in A, a greedy alternating choice supplies the path. In its absence, delete a vertex " +
                        "of crossing degree at most three from A or at most two from B. Stop at two vertices in A " +
                        "or three in B, where the complete crossing gives the required bound."))),
                DescribeRole.Theorem))));
}
