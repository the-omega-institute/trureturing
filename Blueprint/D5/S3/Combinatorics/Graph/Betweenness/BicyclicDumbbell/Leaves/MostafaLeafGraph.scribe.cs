using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves;

internal sealed class MostafaLeafGraphDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The degree profile and scores of a graph with a leaf imply a strict pair-count inequality at order seventeen or greater.",
        H("Strict bounds for bicyclic graphs with leaves"),
        Blocks(
            Describe.Lean(DescribeId.Create("result-1"),
                DeclarationHandle.Create(Dir + "Leaves/MostafaLeafGraph.bicyclic_count_bounds"),
                H("Bounds from degree and score classes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Leaves have zero internal geodesic traffic. The bicyclic degree identity controls the numbers of degree-two and higher-degree vertices. These classes give a lower bound on concordant pairs and an upper bound on discordant pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result-2"),
                DeclarationHandle.Create(Dir + "Leaves/MostafaLeafGraph.strict_bicyclic_with_leaf"),
                H("Strict inequality at large orders"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("For a connected finite simple graph with n vertices, n plus one edges, n at least seventeen and at least one leaf, four times the discordant count is strictly less than n minus six times the concordant count."))),
                DescribeRole.Theorem))));
}
