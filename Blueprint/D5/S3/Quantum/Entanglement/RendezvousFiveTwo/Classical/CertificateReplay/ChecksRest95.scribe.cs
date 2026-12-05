using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksRest95Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksRest95.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Proposed best-response replay trees for specified dense normal selection masks.",
        H("Proposed best-response replay trees for specified dense normal selection masks."),
        Blocks(
            Node("hint-95-1014", "hint_95_1014", "Proposed finite search tree for the selected masks 95 and 1014.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("hint-95-1022", "hint_95_1022", "Proposed finite search tree for the selected masks 95 and 1022.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));


    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
