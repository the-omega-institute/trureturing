using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest505Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest505.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked best-response replay bounds for specified dense normal selection masks.",
        H("Checked best-response replay bounds for specified dense normal selection masks."),
        Blocks(
            Node("hint-505-507", "hint_505_507", "Proposed finite search tree for the selected masks 505 and 507.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-505-507", "check_505_507", "The residual best-response replay for masks 505 and 507 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-505-510", "hint_505_510", "Proposed finite search tree for the selected masks 505 and 510.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-505-510", "check_505_510", "The residual best-response replay for masks 505 and 510 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-505-511", "hint_505_511", "Proposed finite search tree for the selected masks 505 and 511.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-505-511", "check_505_511", "The residual best-response replay for masks 505 and 511 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-505-895", "hint_505_895", "Proposed finite search tree for the selected masks 505 and 895.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-505-895", "check_505_895", "The residual best-response replay for masks 505 and 895 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-505-1019", "hint_505_1019", "Proposed finite search tree for the selected masks 505 and 1019.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-505-1019", "check_505_1019", "The residual best-response replay for masks 505 and 1019 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-505-1022", "hint_505_1022", "Proposed finite search tree for the selected masks 505 and 1022.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-505-1022", "check_505_1022", "The residual best-response replay for masks 505 and 1022 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-505-1023", "hint_505_1023", "Proposed finite search tree for the selected masks 505 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-505-1023", "check_505_1023", "The residual best-response replay for masks 505 and 1023 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
