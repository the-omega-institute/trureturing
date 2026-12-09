using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit;

internal sealed class CharacterCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four low-prime characteristic roots",
        H("The four low-prime characteristic roots"),
        Blocks(Describe.Lean(
            DescribeId.Create("liouville-bracket-checker"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.endpoint_checker_root"),
            H("Soundness of the rational endpoint checker"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For any positive integral parameter and any proposed rational bracket, the checker tests dyadic bounds, exponent bounds and two rational sums. The two signs dominate the infinite tail allowance. Continuity supplies a real root strictly inside every accepted bracket."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("low-prime-liouville-brackets"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.certified_character_root"),
            H("The four low-prime characteristic roots"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Exact rational intervals enclose a zero for each of the four damped Liouville series. All four proposed brackets pass the same checker on 96 terms. Its soundness theorem includes the infinite remainder."))),
            DescribeRole.Theorem))));
}
