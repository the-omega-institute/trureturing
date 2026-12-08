using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit;

internal sealed class CharacterCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four low-prime characteristic roots",
        H("The four low-prime characteristic roots"),
        Blocks(Describe.Lean(
            DescribeId.Create("low-prime-liouville-brackets"),
            DeclarationHandle.Create("D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/CharacterCertificate.certified_character_root"),
            H("The four low-prime characteristic roots"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Exact rational intervals enclose a zero for each of the four damped Liouville series. The endpoint checks cover 96 terms and include the infinite remainder."))),
            DescribeRole.Theorem))));
}
