using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaEdgeTrafficDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Endpoint betweenness comparisons on a degree-two chain with an outside bypass.",
        H("First-edge traffic along a bypassed degree-two chain"),
        Blocks(
            Describe.Lean(DescribeId.Create("chain-bypass-obstruction"),
                DeclarationHandle.Create(Dir + "MostafaEdgeTraffic.not_reverses_of_chain_bypass"),
                H("A bypassed chain excludes two strict endpoint comparisons"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Take a simple path in a finite simple connected graph, with degree two at each interior vertex. The two endpoint scores cannot both lie strictly below their adjacent path scores if an endpoint-to-endpoint walk avoids the path interior. The comparisons themselves force the path to have at least two edges. On a three-vertex path graph the endpoints have score zero and the center has positive score, so the bypass condition is needed.")),
                    Paragraph(Text("First-edge traffic from a vertex across an edge sums, over all other targets, the fraction of shortest walks that start across that edge. The two outgoing values at a degree-two vertex sum to the number of other vertices. An alternate walk bounds the sum of the two traffic values in opposite directions along an edge by that same number. These bounds make forward traffic nondecreasing along the chain, using the complement of backward traffic at the terminal endpoint.")),
                    Paragraph(Text("A bypass provides an alternate walk around each path edge. Each strict score comparison forces more traffic from the endpoint into the chain than from its degree-two neighbor back to it. The two traffic inequalities contradict forward monotonicity and the complementary traffic sum at the first interior vertex."))),
                DescribeRole.Theorem))));
}
