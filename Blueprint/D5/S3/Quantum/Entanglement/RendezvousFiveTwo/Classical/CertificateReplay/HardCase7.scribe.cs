using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase7Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase7.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Replay data for residual case (63,960) restricted to Bob destination 7.",
        H("Replay data for residual case (63,960) restricted to Bob destination 7."),
        Blocks(
            Node("branchrows-7", "branchRows_7", "Literal residual rows after assigning Bob input 3 to destination 7.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchhint-7", "branchHint_7", "Proposed search tree for Bob input 3 assigned destination 7.", DescribeRole.Definition, AssessedProvenance.FromRepo()))));


    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
