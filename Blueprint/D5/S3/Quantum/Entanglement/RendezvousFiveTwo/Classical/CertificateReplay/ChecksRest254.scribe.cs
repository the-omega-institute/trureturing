using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest254Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest254.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked best-response replay bounds for specified dense normal selection masks.",
        H("Checked best-response replay bounds for specified dense normal selection masks."),
        Blocks(
            Node("hint-254-510", "hint_254_510", "Proposed finite search tree for the selected masks 254 and 510.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-510", "check_254_510", "The residual best-response replay for masks 254 and 510 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-254-511", "hint_254_511", "Proposed finite search tree for the selected masks 254 and 511.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-511", "check_254_511", "The residual best-response replay for masks 254 and 511 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-254-990", "hint_254_990", "Proposed finite search tree for the selected masks 254 and 990.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-990", "check_254_990", "The residual best-response replay for masks 254 and 990 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-254-991", "hint_254_991", "Proposed finite search tree for the selected masks 254 and 991.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-991", "check_254_991", "The residual best-response replay for masks 254 and 991 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-254-1006", "hint_254_1006", "Proposed finite search tree for the selected masks 254 and 1006.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-1006", "check_254_1006", "The residual best-response replay for masks 254 and 1006 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-254-1007", "hint_254_1007", "Proposed finite search tree for the selected masks 254 and 1007.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-1007", "check_254_1007", "The residual best-response replay for masks 254 and 1007 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-254-1022", "hint_254_1022", "Proposed finite search tree for the selected masks 254 and 1022.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-1022", "check_254_1022", "The residual best-response replay for masks 254 and 1022 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-254-1023", "hint_254_1023", "Proposed finite search tree for the selected masks 254 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-254-1023", "check_254_1023", "The residual best-response replay for masks 254 and 1023 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
