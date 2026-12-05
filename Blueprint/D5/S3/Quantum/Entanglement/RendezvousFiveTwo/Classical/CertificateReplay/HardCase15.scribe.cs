using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase15.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel replay of residual case (63,960) restricted to Bob destination 15.",
        H("Exact kernel replay of residual case (63,960) restricted to Bob destination 15."),
        Blocks(
            Node("branchrows-15", "branchRows_15", "Literal residual rows after assigning Bob input 3 to destination 15.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchrows-eq-15", "branchRows_eq_15", "The rows obtained by assigning Bob input 3 to destination 15 equal the displayed literal rows.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("branchhint-15", "branchHint_15", "Proposed search tree for Bob input 3 assigned destination 15.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branch-15", "branch_15", "The restricted replay for destination 15 succeeds with budget 24 and fuel 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
