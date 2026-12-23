using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit;

internal sealed class ThresholdDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exactly the primes at least eleven are uniformly stable",
        H("Exactly the primes at least eleven are uniformly stable"),
        Blocks(Describe.Lean(
            DescribeId.Create("prime-uniform-inverse-threshold"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Threshold.prime_uniform_stability_iff"),
            H("Exactly the primes at least eleven are uniformly stable"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The normalized prime-power readings have a horizon-independent inverse error bound exactly at primes eleven and larger."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("low-prime-probability-differences"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Threshold.small_prime_probability_instability"),
            H("The four smaller primes fail on legal probability differences"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For each prime below eleven and each proposed positive bound there are two finite probability laws that violate the bound."))),
            DescribeRole.Theorem))));
}
