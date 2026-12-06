using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksAnd127And1012Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd127And1012.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Proposed best-response replay trees for specified dense normal selection masks.",
        H("Proposed best-response replay trees for specified dense normal selection masks."),
        Blocks(
            Node("hint-127-1012", "hint_127_1012", "Proposed finite search tree for the selected masks 127 and 1012.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));


    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
