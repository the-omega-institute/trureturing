using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest223Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest223.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked best-response replay bounds for specified dense normal selection masks.",
        H("Checked best-response replay bounds for specified dense normal selection masks."),
        Blocks(
            Node("hint-223-510", "hint_223_510", "Proposed finite search tree for the selected masks 223 and 510.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-510", "check_223_510", "The residual best-response replay for masks 223 and 510 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-223-830", "hint_223_830", "Proposed finite search tree for the selected masks 223 and 830.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-830", "check_223_830", "The residual best-response replay for masks 223 and 830 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-223-878", "hint_223_878", "Proposed finite search tree for the selected masks 223 and 878.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-878", "check_223_878", "The residual best-response replay for masks 223 and 878 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-223-886", "hint_223_886", "Proposed finite search tree for the selected masks 223 and 886.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-886", "check_223_886", "The residual best-response replay for masks 223 and 886 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-223-894", "hint_223_894", "Proposed finite search tree for the selected masks 223 and 894.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-894", "check_223_894", "The residual best-response replay for masks 223 and 894 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-223-895", "hint_223_895", "Proposed finite search tree for the selected masks 223 and 895.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-895", "check_223_895", "The residual best-response replay for masks 223 and 895 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-223-1022", "hint_223_1022", "Proposed finite search tree for the selected masks 223 and 1022.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-1022", "check_223_1022", "The residual best-response replay for masks 223 and 1022 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("hint-223-1023", "hint_223_1023", "Proposed finite search tree for the selected masks 223 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("check-223-1023", "check_223_1023", "The residual best-response replay for masks 223 and 1023 succeeds, including its captured-edge budget.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
