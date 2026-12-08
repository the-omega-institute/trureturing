using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit;

internal sealed class StabilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform error bound from prime eleven",
        H("Uniform error bound from prime eleven"),
        Blocks(Describe.Lean(
            DescribeId.Create("prime-ordinal-stability-eleven"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Stability.stable_from_eleven"),
            H("Uniform error bound from prime eleven"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Every finite input error is bounded by 9.231 times the maximum error in its normalized slope readings at primes eleven and larger."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("prime-ordinal-stability-thirteen"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Stability.stable_at_thirteen"),
            H("Sharper error bound at prime thirteen"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("At prime thirteen the constant is 4.785."))),
            DescribeRole.Theorem))));
}
