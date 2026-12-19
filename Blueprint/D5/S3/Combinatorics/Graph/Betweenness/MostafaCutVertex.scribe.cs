using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaCutVertexDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting a maximum-degree vertex preserves mutual reachability under perfect Kendall reversal.",
        H("Maximum-degree vertex deletion under perfect Kendall reversal"),
        Blocks(
            Describe.Lean(DescribeId.Create("maximum-degree-deletion"),
                DeclarationHandle.Create(Dir + "MostafaCutVertex.preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one"),
                H("Reachability after deleting a maximum-degree vertex"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("In a finite simple connected graph, tau-b equal to minus one forces the Kendall denominator to be positive. The denominator is a real square root, and division by zero gives zero in the formal definition. The equality forces strictly reversed scores for unequal degrees and equal scores for equal degrees. Every maximum-degree vertex thus minimizes native geodesic betweenness.")),
                    Paragraph(Text("If deleting a vertex disconnects the graph, take a smallest remaining component and a vertex in that component farthest from the deleted vertex in the original graph distance. Every endpoint pair crossing from the component to its complement among the remaining vertices contributes one to the deleted vertex. A shortest walk through the farthest vertex with that vertex internal must have both endpoints in its component. Its betweenness is at most the number of unordered pairs among the other vertices of the component, strictly below the crossing-pair count. Hence deleting a minimizer preserves mutual reachability."))),
                DescribeRole.Theorem))));
}
