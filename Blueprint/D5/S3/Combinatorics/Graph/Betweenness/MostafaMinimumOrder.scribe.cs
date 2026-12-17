using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Betweenness;

internal sealed class MostafaMinimumOrderDocument : IScribeDocumentDefinition
{
    private const string Dir = "D5/S3/Combinatorics/Graph/Betweenness/";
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
            Describe.Lean(DescribeId.Create("eight-vertex-witness"),
                DeclarationHandle.Create(Dir + "MostafaReversalWitness.witness"), H("Eight-vertex witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Match a triangle to an independent triple. Join all three independent vertices to both vertices of an adjacent pair. The six degree-three vertices have betweenness two, and the two degree-four vertices have betweenness three halves. The twelve pairs across classes are discordant and all sixteen other pairs are ties in both scores. The resulting gamma, tau-b and rho each equal minus one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("small-order-exclusion"),
                DeclarationHandle.Create(Dir + "MostafaSmallGraphs.exists_nondiscordant"), H("Exclusion through order seven"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("The Yoshida prefix catalogues cover every graph through order seven after a permutation and a possible complement. Kernel reduction checks both choices for each entry. Every connected entry with two degree values has a cross-class comparison that fails strict reversal. A graph isomorphism preserves degree and bijects the shortest walks, preserving membership of the scored vertex."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimum-order"),
                DeclarationHandle.Create(Dir + "MostafaMinimumOrder.minimum_order"), H("Attained minimum order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text("Every connected finite simple graph with simultaneous reversal and two degree values has at least eight vertices. The eight-vertex witness attains this bound."))),
                DescribeRole.Theorem))));
}
