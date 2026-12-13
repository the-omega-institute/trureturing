using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tournaments;

internal sealed class EqualIndegreeParityFibGrowthDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Tournaments/EqualIndegreeParity/FibGrowth.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At some odd order, the shifted Fibonacci number beats every fixed multiple of a smaller positive exponential.",
        H("Fibonacci growth along odd orders"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("odd-order-fibonacci-growth"),
                DeclarationHandle.Create(Prefix + "exists_odd_mul_pow_lt_fib_sub_one"),
                H("Shifted Fibonacci growth at an odd order"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every real C and every real b with 0 < b < φ, some odd natural N ≥ 3 satisfies C bᴺ < F(N − 1). The golden-ratio identity bounds φ raised to N − 3 by the shifted Fibonacci term. The larger base eventually dominates, so an odd witness can be chosen."))),
                DescribeRole.Theorem)),
        []));
}
