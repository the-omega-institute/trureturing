using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase2Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase2.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel replay of residual case (63,960) restricted to Bob destination 2.",
        H("Exact kernel replay of residual case (63,960) restricted to Bob destination 2."),
        Blocks(
            Node("branchrows-2", "branchRows_2", "Literal residual rows after assigning Bob input 3 to destination 2.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchrows-eq-2", "branchRows_eq_2", "The rows obtained by assigning Bob input 3 to destination 2 equal the displayed literal rows.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("branchhint-2", "branchHint_2", "Proposed search tree for Bob input 3 assigned destination 2.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branch-2", "branch_2", "The restricted replay for destination 2 succeeds with budget 24 and fuel 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
