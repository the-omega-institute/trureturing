using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest511Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest511.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked best-response replay bounds for specified dense normal selection masks.",
        H("Checked best-response replay bounds for specified dense normal selection masks."),
        Blocks(
            Node("hint-511-511", "hint_511_511", "Proposed finite search tree for the selected masks 511 and 511.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-511-511", "check_511_511", "The residual best-response replay for masks 511 and 511 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-511-767", "hint_511_767", "Proposed finite search tree for the selected masks 511 and 767.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-511-767", "check_511_767", "The residual best-response replay for masks 511 and 767 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-511-1016", "hint_511_1016", "Proposed finite search tree for the selected masks 511 and 1016.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-511-1016", "check_511_1016", "The residual best-response replay for masks 511 and 1016 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-511-1017", "hint_511_1017", "Proposed finite search tree for the selected masks 511 and 1017.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-511-1017", "check_511_1017", "The residual best-response replay for masks 511 and 1017 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-511-1019", "hint_511_1019", "Proposed finite search tree for the selected masks 511 and 1019.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-511-1019", "check_511_1019", "The residual best-response replay for masks 511 and 1019 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-511-1023", "hint_511_1023", "Proposed finite search tree for the selected masks 511 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-511-1023", "check_511_1023", "The residual best-response replay for masks 511 and 1023 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
