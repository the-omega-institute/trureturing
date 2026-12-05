using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksAnd79And956Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd79And956.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked best-response replay bounds for specified dense normal selection masks.",
        H("Checked best-response replay bounds for specified dense normal selection masks."),
        Blocks(
            Node("hint-79-956", "hint_79_956", "Proposed finite search tree for the selected masks 79 and 956.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-79-956", "check_79_956", "The residual best-response replay for masks 79 and 956 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
