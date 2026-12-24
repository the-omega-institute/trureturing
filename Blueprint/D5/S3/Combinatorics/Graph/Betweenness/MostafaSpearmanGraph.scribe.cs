using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaSpearmanGraphDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph.";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unordered geodesic score and the degree and zero-score conditions for the rank estimate.",
        H("Degree classes and geodesic betweenness"),
        Blocks(
            Describe.Lean(DescribeId.Create("unordered-betweenness"),
                DeclarationHandle.Create(Owner + "betweenness"), H("Unordered geodesic betweenness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Sum one shortest-path fraction per unordered off-diagonal pair outside the scored vertex. The unordered fraction is well defined by "), Ref("D5/S3/Combinatorics/Graph/Betweenness/UnicyclicScoreClasses.pathFraction_swap"), Text("."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("graph-classes"),
                DeclarationHandle.Create(Owner + "source_graph_hypotheses"), H("The graph hypotheses for finite ranks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Both source graph classes have positive degree, a leaf, at most as many hubs as leaves, and at least one vertex of positive betweenness. In the unicyclic case a hub on the unique cycle supplies the positive score. The source statement uses the native edge-set cardinality."))),
                DescribeRole.Theorem))));
}
