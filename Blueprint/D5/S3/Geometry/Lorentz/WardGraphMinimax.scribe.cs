using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class WardGraphMinimaxDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Lorentz/WardGraphMinimax.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The endpoint graph determines the optimal root recovery error from finite indexed Ward readings.",
        H("Minimax recovery from indexed Ward readings"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("indexed-ward-minimax"),
                DeclarationHandle.Create(Prefix + "indexed_ward_minimax"),
                H("The shortest odd walk attains the minimax error"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Use a finite vertex type and a finite index type of observations, each with two distinct endpoints and a nonnegative real error budget. An observation differs from the mean of the endpoint residuals by at most its budget. Parallel and reversed observations are allowed, and the guarantee quantifies over arbitrary real residuals and compatible transcripts.")),
                    Paragraph(Text("Selecting the minimum-budget observation in each unordered endpoint pair preserves the attainable risks. Conversely, repeating a compatible compressed observation across its original indices meets each original budget.")),
                    Paragraph(Text("If the endpoint graph is connected and nonbipartite, a minimizing walk between the two root lifts is attained in the weighted bipartite double cover. Projecting it gives an odd closed walk whose alternating estimator attains the minimum uniform error. The distance difference on the two sheets gives opposite root residuals fitting the same transcript. Zero budgets are allowed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("indexed-ward-bipartite"),
                DeclarationHandle.Create(Prefix + "indexed_ward_bipartite_risks_eq_empty"),
                H("A bipartite endpoint graph has no finite uniform guarantee"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A two-coloring assigns opposite residuals at the endpoints of each reading. The magnitude of this alternating residual can be arbitrarily large at the chosen root while all observations remain zero. The same transcript is compatible with its negative."))),
                DescribeRole.Theorem)
        ), []));
}
