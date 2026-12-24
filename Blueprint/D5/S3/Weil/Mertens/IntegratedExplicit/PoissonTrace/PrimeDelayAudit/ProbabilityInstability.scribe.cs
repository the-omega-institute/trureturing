using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit;

internal sealed class ProbabilityInstabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A power-law bound on the truncated character reading",
        H("A power-law bound on the truncated character reading"),
        Blocks(Describe.Lean(
            DescribeId.Create("truncated-liouville-witness"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/ProbabilityInstability.low_prime_witness_bound"),
            H("A power-law bound on the truncated character reading"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Truncating a multiplicative character at a zero of the weighted series leaves readings bounded by the discarded tail. The first input coordinate has absolute value one."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("probability-discrepancy-instability"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/ProbabilityInstability.probability_instability"),
            H("Failure of a uniform bound on probability differences"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("A finite zero-sum discrepancy gives two preparations with the same horizon. Their ratio of input to output errors exceeds any proposed constant."))),
            DescribeRole.Theorem))));
}
