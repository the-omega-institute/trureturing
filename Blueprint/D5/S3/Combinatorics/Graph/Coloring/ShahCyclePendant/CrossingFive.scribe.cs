using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class CrossingFiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/CrossingFive.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An edge bound for crossings without an alternating path on five vertices.",
        H("Alternating paths on five vertices"),
        Blocks(
            Describe.Lean(DescribeId.Create("shah-crossing-five"), DeclarationHandle.Create(Prefix + "CrossingFive"),
                H("The crossing configuration"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The vertices occur in the order B, A, B, A, B, with an edge at each step. " +
                    "Vertices on the same side are distinct. For disjoint sides all five vertices are distinct."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("shah-crossing-five-bound"),
                DeclarationHandle.Create(Prefix + "crossingEdges_add_two_le_of_no_crossingFive"),
                H("Edge bound when the configuration is absent"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose A has at least one vertex and B has at least two. With the crossing configuration " +
                    "absent, the number of adjacent pairs in A × B plus two is at most twice the size of A " +
                    "plus the size of B. The proof deletes a vertex of crossing degree at most two from A or " +
                    "at most one from B. If neither vertex exists, greedy choices give the configuration."))),
                DescribeRole.Theorem))));
}
