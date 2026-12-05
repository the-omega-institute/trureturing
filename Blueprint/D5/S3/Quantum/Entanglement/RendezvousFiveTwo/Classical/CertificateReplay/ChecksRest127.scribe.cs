using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest127Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest127.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked best-response replay bounds for specified dense normal selection masks.",
        H("Checked best-response replay bounds for specified dense normal selection masks."),
        Blocks(
            Node("hint-127-981", "hint_127_981", "Proposed finite search tree for the selected masks 127 and 981.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-981", "check_127_981", "The residual best-response replay for masks 127 and 981 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-127-982", "hint_127_982", "Proposed finite search tree for the selected masks 127 and 982.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-982", "check_127_982", "The residual best-response replay for masks 127 and 982 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-127-983", "hint_127_983", "Proposed finite search tree for the selected masks 127 and 983.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-983", "check_127_983", "The residual best-response replay for masks 127 and 983 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-127-990", "hint_127_990", "Proposed finite search tree for the selected masks 127 and 990.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-990", "check_127_990", "The residual best-response replay for masks 127 and 990 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-127-991", "hint_127_991", "Proposed finite search tree for the selected masks 127 and 991.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-991", "check_127_991", "The residual best-response replay for masks 127 and 991 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-127-1013", "hint_127_1013", "Proposed finite search tree for the selected masks 127 and 1013.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-1013", "check_127_1013", "The residual best-response replay for masks 127 and 1013 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-127-1015", "hint_127_1015", "Proposed finite search tree for the selected masks 127 and 1015.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-1015", "check_127_1015", "The residual best-response replay for masks 127 and 1015 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-127-1023", "hint_127_1023", "Proposed finite search tree for the selected masks 127 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-127-1023", "check_127_1023", "The residual best-response replay for masks 127 and 1023 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
