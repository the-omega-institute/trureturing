using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase1Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase1.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel replay of residual case (63,960) restricted to Bob destination 1.",
        H("Exact kernel replay of residual case (63,960) restricted to Bob destination 1."),
        Blocks(
            Node("branchrows-1", "branchRows_1", "Literal residual rows after assigning Bob input 3 to destination 1.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchrows-eq-1", "branchRows_eq_1", "The rows obtained by assigning Bob input 3 to destination 1 equal the displayed literal rows.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("branchhint-1", "branchHint_1", "Proposed search tree for Bob input 3 assigned destination 1.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branch-1", "branch_1", "The restricted replay for destination 1 succeeds with budget 24 and fuel 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
