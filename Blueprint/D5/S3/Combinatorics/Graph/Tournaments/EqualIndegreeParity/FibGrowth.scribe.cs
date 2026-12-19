using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity;

internal sealed class EqualIndegreeParityFibGrowthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each positive base below the golden ratio and each fixed coefficient, the shifted Fibonacci number eventually exceeds the resulting exponential.",
        H("Eventual Fibonacci growth"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eventual-fibonacci-growth"),
                DeclarationHandle.Create(Prefix + "eventually_mul_pow_lt_fib_sub_one"),
                H("Eventual bound for the shifted Fibonacci sequence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every real C and every real b with 0 < b < φ, there is a natural threshold M ≥ 3 such that C bᴺ < F(N − 1) for every N ≥ M. The golden-ratio identity bounds φ raised to N − 3 by the shifted Fibonacci term. The tournament proof can then choose an odd order above the threshold."))),
                DescribeRole.Theorem)),
        []));
}
