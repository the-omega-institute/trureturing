using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class ChecksAnd231And760Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd231And760.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Proposed best-response replay trees for specified dense normal selection masks.",
        H("Proposed best-response replay trees for specified dense normal selection masks."),
        Blocks(
            Node("hint-231-760", "hint_231_760", "Proposed finite search tree for the selected masks 231 and 760.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));


    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
