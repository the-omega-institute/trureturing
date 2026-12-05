using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay;

internal sealed class HardCase10Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/HardCase10.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact kernel replay of residual case (63,960) restricted to Bob destination 10.",
        H("Exact kernel replay of residual case (63,960) restricted to Bob destination 10."),
        Blocks(
            Node("branchrows-10", "branchRows_10", "Literal residual rows after assigning Bob input 3 to destination 10.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branchrows-eq-10", "branchRows_eq_10", "The rows obtained by assigning Bob input 3 to destination 10 equal the displayed literal rows.", DescribeRole.Theorem, AssessedProvenance.FromRepo()),
            Node("branchhint-10", "branchHint_10", "Proposed search tree for Bob input 3 assigned destination 10.", DescribeRole.Definition, AssessedProvenance.FromRepo()),
            Node("branch-10", "branch_10", "The restricted replay for destination 10 succeeds with budget 24 and fuel 15.", DescribeRole.Theorem, AssessedProvenance.FromRepo()))));

    private static DocumentBlock Node(string id, string declaration, string description,
        DescribeRole role, AssessedProvenance provenance) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(declaration), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(description))), role);
}
