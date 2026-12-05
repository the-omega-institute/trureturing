using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961;

internal sealed class CoreDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact initial rows and root choices for residual case (63,961).", H("Exact initial rows and root choices for residual case (63,961)."), Blocks(
            Describe.Lean(DescribeId.Create("initialrows"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.initialRows"), H("initialRows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Literal residual rows for masks 63 and 961."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("choices"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.choices"), H("choices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Literal list of legal Bob destinations for mask 961."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("initialrows-eq"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.initialRows_eq"), H("initialRows_eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The literal initial rows equal the residual rows for masks 63 and 961."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("choices-eq"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.choices_eq"), H("choices_eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The displayed choices equal the admissible destinations for mask 961."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("count-eq"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.count_eq"), H("count_eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The selected meeting vertex captures 13 wins."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("root-choices"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.root_choices"), H("root_choices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("At Bob input 3 the possible destinations are [1, 2, 5, 6, 7, 9, 10, 11, 15]."))), DescribeRole.Theorem))));
}
