using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest239Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest239.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Proposed best-response replay trees for specified dense normal selection masks.",
        H("Proposed best-response replay trees for specified dense normal selection masks."),
        Blocks(
            Node("hint-239-764", "hint_239_764", "Proposed finite search tree for the selected masks 239 and 764.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-765", "hint_239_765", "Proposed finite search tree for the selected masks 239 and 765.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-766", "hint_239_766", "Proposed finite search tree for the selected masks 239 and 766.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-767", "hint_239_767", "Proposed finite search tree for the selected masks 239 and 767.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-956", "hint_239_956", "Proposed finite search tree for the selected masks 239 and 956.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-957", "hint_239_957", "Proposed finite search tree for the selected masks 239 and 957.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-958", "hint_239_958", "Proposed finite search tree for the selected masks 239 and 958.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-959", "hint_239_959", "Proposed finite search tree for the selected masks 239 and 959.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1004", "hint_239_1004", "Proposed finite search tree for the selected masks 239 and 1004.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1005", "hint_239_1005", "Proposed finite search tree for the selected masks 239 and 1005.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1006", "hint_239_1006", "Proposed finite search tree for the selected masks 239 and 1006.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1007", "hint_239_1007", "Proposed finite search tree for the selected masks 239 and 1007.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1013", "hint_239_1013", "Proposed finite search tree for the selected masks 239 and 1013.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1014", "hint_239_1014", "Proposed finite search tree for the selected masks 239 and 1014.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1015", "hint_239_1015", "Proposed finite search tree for the selected masks 239 and 1015.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1016", "hint_239_1016", "Proposed finite search tree for the selected masks 239 and 1016.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1017", "hint_239_1017", "Proposed finite search tree for the selected masks 239 and 1017.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1018", "hint_239_1018", "Proposed finite search tree for the selected masks 239 and 1018.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1019", "hint_239_1019", "Proposed finite search tree for the selected masks 239 and 1019.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1020", "hint_239_1020", "Proposed finite search tree for the selected masks 239 and 1020.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1021", "hint_239_1021", "Proposed finite search tree for the selected masks 239 and 1021.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1022", "hint_239_1022", "Proposed finite search tree for the selected masks 239 and 1022.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-239-1023", "hint_239_1023", "Proposed finite search tree for the selected masks 239 and 1023.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));


    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
