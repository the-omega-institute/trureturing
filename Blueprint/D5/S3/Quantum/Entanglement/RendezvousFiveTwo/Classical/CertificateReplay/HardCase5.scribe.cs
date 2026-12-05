using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase5Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase5.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel replay of residual case (63,960) restricted to Bob destination 5.",
        H("Exact kernel replay of residual case (63,960) restricted to Bob destination 5."),
        Blocks(
            Node("branchrows-5", "branchRows_5", "Literal residual rows after assigning Bob input 3 to destination 5.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchrows-eq-5", "branchRows_eq_5", "The rows obtained by assigning Bob input 3 to destination 5 equal the displayed literal rows.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("branchhint-5", "branchHint_5", "Proposed search tree for Bob input 3 assigned destination 5.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branch-5", "branch_5", "The restricted replay for destination 5 succeeds with budget 24 and fuel 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
