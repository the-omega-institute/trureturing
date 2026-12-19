using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaMinimumOrderDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/";
    private const string Slug = "mostafa-2026-minimum-order";
    private static readonly LibraryNoteRef Paper = LibraryNoteRef.Create("D5/L/GraphMetrics/mostafa2026cyclomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained minimum order for two degree values in Mostafa's Problem 4.",
        H("Minimum order for two degree classes"),
        Blocks(
            Describe.Lean(DescribeId.Create("source-reversal"),
                DeclarationHandle.Create(Dir + "MostafaPerfectReversal.Reverses"), H("Simultaneous reversal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Degree diversity is the cardinality of the degree image. Goodman–Kruskal gamma and Kendall tau-b count unordered pairs of distinct vertices. The two factors under the Kendall square root count pairs untied in degree and pairs untied in betweenness, respectively. Spearman rho is the Pearson correlation of ascending midranks. Each denominator is positive."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("strict-cross-class"),
                DeclarationHandle.Create(Dir + "MostafaPerfectReversal.strict_cross_class"), H("Strict reversal across degree classes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("A positive Kendall denominator and tau-b equal to minus one force zero concordant pairs and zero pairs tied only in betweenness. Every pair of different degrees therefore has strictly reversed betweenness."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("bounded-geodesics"),
                DeclarationHandle.Create(Dir + "BoundedGeodesics.firstWalkLength_eq"), H("First nonempty walk layer"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("A shortest walk is a path of length below the vertex count. Scanning the native walk layers in increasing length therefore finds the graph distance exactly when the endpoints are reachable."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-betweenness"),
                DeclarationHandle.Create(Dir + "BoundedGeodesics.score_eq_betweenness"), H("Exact native betweenness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Each nonempty shortest layer gives the denominator and its restriction to walks through the vertex gives the numerator. The ordered representatives enumerate the unordered pairs outside the vertex once."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-order-exclusion"),
                DeclarationHandle.Create(Dir + "MostafaSmallGraphs.result"), H("Exclusion through order seven"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("The refuted claim asserts strict cross-class reversal in a connected graph of order one through seven with two degree values. The Yoshida prefix catalogues cover these graphs after a permutation and a possible complement. Kernel reduction checks both orientations of every entry. A graph isomorphism preserves degree and bijects the shortest walks, preserving membership of the scored vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimum-order"),
                DeclarationHandle.Create(Dir + "MostafaMinimumOrder.minimum_order"), H("Attained minimum order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text("Every connected finite simple graph with simultaneous reversal and two degree values has at least eight vertices. Perfect Kendall reversal forces strict cross-class reversal, which the finite refutation excludes through order seven.")),
                    Paragraph(Text("For attainment, match a triangle to an independent triple and join all three independent vertices to both vertices of an adjacent pair. The proof checks reachability from vertex zero and checks the shortest-walk scores. The search and score soundness theorems establish connectivity and native betweenness. The six degree-three vertices have betweenness two, and the two degree-four vertices have betweenness three halves. The twelve cross-class pairs are discordant, and the other sixteen pairs tie in both scores. All three denominators are positive, and gamma, tau-b and rho each equal minus one.")),
                    Paragraph(Text("This settles the order component at degree diversity two. The minimum cyclomatic number and the minima at larger degree diversity remain separate questions."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Proved)))));
}
