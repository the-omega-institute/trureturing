using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class PrizmicOrder42BoundDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Bound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every simple cubic graph on forty-two vertices with diameter at least seven has Wiener index at least 2787.",
        H("Universal cubic order-42 Wiener lower bound"),
        Blocks(
            Node("vertex", "Vertex type", "Vertex", "The graph is considered on the forty-two-element type Fin 42.", DescribeRole.Definition),
            Node("class", "Order-42 cubic graph class", "InClass", "InClass G means that G is connected and every vertex has degree 3.", DescribeRole.Definition),
            Node("wiener", "Wiener index", "wiener", "The Wiener index is the sum of Mathlib shortest-path distances over strictly increasing pairs of vertices, so every unordered distinct pair is counted once.", DescribeRole.Definition),
            Node("lower-bound", "Diameter-seven lower bound", "wiener_ge_2787_of_diam_ge_seven", "For every graph on Fin 42 that is cubic and has diameter at least 7, the Wiener index is at least 2787. The diameter threshold implies connectedness by Mathlib’s connected_iff_diam_ne_zero. The ordered baseline is 5502. Two disjoint radius-two balls around vertices at distance at least 7 force the sum of ball deficits and distance excess to be at least 72, giving 2W ≥ 5574.", DescribeRole.Theorem),
            Node("diameter-lower", "Moore diameter lower bound", "four_le_diam", "Every graph in InClass has diameter at least 4 because a cubic radius-three ball has at most 22 vertices.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) => Describe.Lean(
        DescribeId.Create("prizmic-order42-bound-" + id),
        DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
