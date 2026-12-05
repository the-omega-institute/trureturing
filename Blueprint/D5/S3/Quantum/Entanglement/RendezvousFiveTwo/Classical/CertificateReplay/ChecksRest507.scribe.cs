using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest507Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest507.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked best-response replay bounds for specified dense normal selection masks.",
        H("Checked best-response replay bounds for specified dense normal selection masks."),
        Blocks(
            Node("hint-507-507", "hint_507_507", "Proposed finite search tree for the selected masks 507 and 507.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-507", "check_507_507", "The residual best-response replay for masks 507 and 507 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-509", "hint_507_509", "Proposed finite search tree for the selected masks 507 and 509.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-509", "check_507_509", "The residual best-response replay for masks 507 and 509 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-511", "hint_507_511", "Proposed finite search tree for the selected masks 507 and 511.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-511", "check_507_511", "The residual best-response replay for masks 507 and 511 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-759", "hint_507_759", "Proposed finite search tree for the selected masks 507 and 759.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-759", "check_507_759", "The residual best-response replay for masks 507 and 759 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-766", "hint_507_766", "Proposed finite search tree for the selected masks 507 and 766.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-766", "check_507_766", "The residual best-response replay for masks 507 and 766 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-767", "hint_507_767", "Proposed finite search tree for the selected masks 507 and 767.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-767", "check_507_767", "The residual best-response replay for masks 507 and 767 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-955", "hint_507_955", "Proposed finite search tree for the selected masks 507 and 955.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-955", "check_507_955", "The residual best-response replay for masks 507 and 955 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-959", "hint_507_959", "Proposed finite search tree for the selected masks 507 and 959.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-959", "check_507_959", "The residual best-response replay for masks 507 and 959 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-1016", "hint_507_1016", "Proposed finite search tree for the selected masks 507 and 1016.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-1016", "check_507_1016", "The residual best-response replay for masks 507 and 1016 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-1017", "hint_507_1017", "Proposed finite search tree for the selected masks 507 and 1017.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-1017", "check_507_1017", "The residual best-response replay for masks 507 and 1017 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-1019", "hint_507_1019", "Proposed finite search tree for the selected masks 507 and 1019.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-1019", "check_507_1019", "The residual best-response replay for masks 507 and 1019 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-1020", "hint_507_1020", "Proposed finite search tree for the selected masks 507 and 1020.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-1020", "check_507_1020", "The residual best-response replay for masks 507 and 1020 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-1021", "hint_507_1021", "Proposed finite search tree for the selected masks 507 and 1021.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-1021", "check_507_1021", "The residual best-response replay for masks 507 and 1021 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-507-1023", "hint_507_1023", "Proposed finite search tree for the selected masks 507 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-507-1023", "check_507_1023", "The residual best-response replay for masks 507 and 1023 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
