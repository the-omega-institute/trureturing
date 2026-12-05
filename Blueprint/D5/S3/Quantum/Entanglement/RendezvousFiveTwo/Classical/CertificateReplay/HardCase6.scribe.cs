using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase6Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase6.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel replay of residual case (63,960) restricted to Bob destination 6.",
        H("Exact kernel replay of residual case (63,960) restricted to Bob destination 6."),
        Blocks(
            Node("branchrows-6", "branchRows_6", "Literal residual rows after assigning Bob input 3 to destination 6.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchrows-eq-6", "branchRows_eq_6", "The rows obtained by assigning Bob input 3 to destination 6 equal the displayed literal rows.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("branchhint-6", "branchHint_6", "Proposed search tree for Bob input 3 assigned destination 6.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branch-6", "branch_6", "The restricted replay for destination 6 succeeds with budget 24 and fuel 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
