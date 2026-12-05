using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961;

internal sealed class CoreDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Initial row and destination tables for replaying residual case (63,961).", H("Initial row and destination tables for replaying residual case (63,961)."), Blocks(
            Describe.Lean(DescribeId.Create("initialrows"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.initialRows"), H("initialRows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Literal residual rows for masks 63 and 961."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("choices"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Core.choices"), H("choices"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Literal list of legal Bob destinations for mask 961."))), DescribeRole.Definition))));




}
