using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaEdgeTrafficDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A degree-two chain with an outside bypass obstructs simultaneous reversal.",
        H("First-edge traffic along a bypassed degree-two chain"),
        Blocks(
            Describe.Lean(DescribeId.Create("chain-bypass-obstruction"),
                DeclarationHandle.Create(Dir + "MostafaEdgeTraffic.not_reverses_of_chain_bypass"),
                H("A bypassed chain rules out simultaneous reversal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("In a finite simple connected graph, take a simple path of length at least two with degree two at each interior vertex and degree greater than two at both endpoints. An endpoint-to-endpoint walk whose support avoids the path interior gives an alternate walk around each path edge.")),
                    Paragraph(Text("First-edge traffic from a vertex across an edge sums, over all other targets, the fraction of shortest walks that start across that edge. The two outgoing values at a degree-two vertex sum to the number of other vertices. An alternate walk bounds the sum of the two traffic values in opposite directions along an edge by that same number. These bounds make forward traffic nondecreasing along the chain, using the complement of backward traffic at the terminal endpoint.")),
                    Paragraph(Text("Strict betweenness reversal forces more traffic from the higher-degree endpoint into the chain than from its degree-two neighbor back to it, at both ends. The two strict inequalities contradict forward monotonicity and the complementary traffic sum at the first interior vertex."))),
                DescribeRole.Theorem))));
}
