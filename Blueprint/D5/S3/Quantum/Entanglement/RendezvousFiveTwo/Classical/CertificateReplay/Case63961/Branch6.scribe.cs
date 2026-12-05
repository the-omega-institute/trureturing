using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961;

internal sealed class Branch6Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact restricted replay for residual case (63,961) with Bob destination 6.", H("Exact restricted replay for residual case (63,961) with Bob destination 6."), Blocks(
            Describe.Lean(DescribeId.Create("branchrows-6"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6.branchRows_6"), H("branchRows_6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Residual rows following assignment of Bob input 3 to destination 6."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchhint-6"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6.branchHint_6"), H("branchHint_6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Proposed search tree for this restricted problem."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchrows-eq-6"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6.branchRows_eq_6"), H("branchRows_eq_6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The displayed rows agree exactly with restriction at input 3 and destination 6."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-6"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch6.branch_6"), H("branch_6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The restricted replay passes with budget 23 and fuel 15."))), DescribeRole.Theorem))));
}
