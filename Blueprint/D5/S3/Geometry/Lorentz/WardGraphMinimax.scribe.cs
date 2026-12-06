using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class WardGraphMinimaxDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shortest weighted crossing of the bipartite double cover gives the optimal Ward recovery radius.",
        H("Minimax recovery from weighted Ward readings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-graph-ward-minimax"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/WardGraphMinimax.weighted_graph_ward_minimax"),
                H("The shortest odd walk attains the minimax error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take a finite connected nonbipartite simple graph with nonnegative real edge weights. A reading on an edge differs from the mean of its endpoint residuals by at most its weight. The guarantee permits arbitrary real residual vectors and any transcript satisfying all edge budgets.")),
                    Paragraph(Text("The bipartite double cover is connected because the reachable sheets would otherwise color the base graph. Nonnegative weights let closed subwalks be deleted without increasing cost. There are finitely many simple paths, so the minimum cost between the root lifts is attained. The lift swaps preserve cost, and the minimizing crossing projects to a closed odd walk.")),
                    Paragraph(Text("Alternating the readouts along that walk guarantees error at most its cost. The signed difference of the two lift distances and its negative both admit the zero transcript and take opposite values at the root. Every estimator therefore has uniform error at least the walk cost. Zero weights are allowed."))),
                DescribeRole.Theorem)
        ), []));
}
