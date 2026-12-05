using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase11Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase11.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel replay of residual case (63,960) restricted to Bob destination 11.",
        H("Exact kernel replay of residual case (63,960) restricted to Bob destination 11."),
        Blocks(
            Node("branchrows-11", "branchRows_11", "Literal residual rows after assigning Bob input 3 to destination 11.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchrows-eq-11", "branchRows_eq_11", "The rows obtained by assigning Bob input 3 to destination 11 equal the displayed literal rows.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("branchhint-11", "branchHint_11", "Proposed search tree for Bob input 3 assigned destination 11.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branch-11", "branch_11", "The restricted replay for destination 11 succeeds with budget 24 and fuel 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
