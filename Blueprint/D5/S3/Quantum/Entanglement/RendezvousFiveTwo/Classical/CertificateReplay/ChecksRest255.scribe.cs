using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest255Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest255.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Proposed best-response replay trees for specified dense normal selection masks.",
        H("Proposed best-response replay trees for specified dense normal selection masks."),
        Blocks(
            Node("hint-255-494", "hint_255_494", "Proposed finite search tree for the selected masks 255 and 494.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-495", "hint_255_495", "Proposed finite search tree for the selected masks 255 and 495.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-506", "hint_255_506", "Proposed finite search tree for the selected masks 255 and 506.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-507", "hint_255_507", "Proposed finite search tree for the selected masks 255 and 507.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-510", "hint_255_510", "Proposed finite search tree for the selected masks 255 and 510.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-511", "hint_255_511", "Proposed finite search tree for the selected masks 255 and 511.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-878", "hint_255_878", "Proposed finite search tree for the selected masks 255 and 878.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-879", "hint_255_879", "Proposed finite search tree for the selected masks 255 and 879.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-886", "hint_255_886", "Proposed finite search tree for the selected masks 255 and 886.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-887", "hint_255_887", "Proposed finite search tree for the selected masks 255 and 887.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-894", "hint_255_894", "Proposed finite search tree for the selected masks 255 and 894.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-895", "hint_255_895", "Proposed finite search tree for the selected masks 255 and 895.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-974", "hint_255_974", "Proposed finite search tree for the selected masks 255 and 974.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-975", "hint_255_975", "Proposed finite search tree for the selected masks 255 and 975.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-990", "hint_255_990", "Proposed finite search tree for the selected masks 255 and 990.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-991", "hint_255_991", "Proposed finite search tree for the selected masks 255 and 991.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-998", "hint_255_998", "Proposed finite search tree for the selected masks 255 and 998.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-999", "hint_255_999", "Proposed finite search tree for the selected masks 255 and 999.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-1003", "hint_255_1003", "Proposed finite search tree for the selected masks 255 and 1003.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-1004", "hint_255_1004", "Proposed finite search tree for the selected masks 255 and 1004.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-1005", "hint_255_1005", "Proposed finite search tree for the selected masks 255 and 1005.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-1006", "hint_255_1006", "Proposed finite search tree for the selected masks 255 and 1006.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-1007", "hint_255_1007", "Proposed finite search tree for the selected masks 255 and 1007.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-1022", "hint_255_1022", "Proposed finite search tree for the selected masks 255 and 1022.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-255-1023", "hint_255_1023", "Proposed finite search tree for the selected masks 255 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));


    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
