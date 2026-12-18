using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaCycleRankDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/";
    private const string Slug = "mostafa-2026-minimum-cycle-rank";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained minimum cycle rank for two degree values in Mostafa's Problem 4.",
        H("Minimum cycle rank for two degree classes"),
        Blocks(
            Describe.Lean(DescribeId.Create("source-reversal"),
                DeclarationHandle.Create(Dir + "MostafaPerfectReversal.Reverses"), H("Simultaneous reversal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("The score sums fractional shortest-path contributions over unordered pairs of distinct endpoints outside the scored vertex. The three source correlations have positive denominators and equal minus one. The degree image has cardinality two. Spearman rho uses ascending midranks."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("minimum-cycle-rank"),
                DeclarationHandle.Create(Dir + "MostafaCycleRank.minimum_cycle_rank_all_orders"),
                H("Attained minimum cycle rank"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Every finite simple connected graph with simultaneous reversal and exactly two degree values has cycle rank at least six. A leaf has score zero and cannot strictly exceed the scores of the higher-degree vertices. If the smaller degree were two, "),
                        Ref("D5/B/S3/Combinatorics/Graph/Betweenness/MostafaCutVertex"),
                        Text(" supplies the deletion property used to obtain a chain between distinct higher-degree vertices and a bypass of its interior. Strict cross-class reversal makes each endpoint score lower than its adjacent interior score. Those two comparisons contradict "),
                        Ref("D5/B/S3/Combinatorics/Graph/Betweenness/MostafaEdgeTraffic"), Text(".")),
                    Paragraph(Text("With minimum degree at least three, handshaking makes a cycle rank below six possible only at order at most eight. The minimum-order theorem gives order at least eight. At order eight, a rank below six forces twelve edges and degree three at every vertex, violating degree diversity two.")),
                    Paragraph(Text("The native minimum-order graph has eight vertices and thirteen edges, so it attains cycle rank six. The theorem quantifies over all finite orders at degree diversity two. The minima at degree diversity three and above are outside its scope."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved)))));
}
