using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961;

internal sealed class Branch10Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact restricted replay for residual case (63,961) with Bob destination 10.", H("Exact restricted replay for residual case (63,961) with Bob destination 10."), Blocks(
            Describe.Lean(DescribeId.Create("branchrows-10"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch10.branchRows_10"), H("branchRows_10"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Residual rows following assignment of Bob input 3 to destination 10."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchhint-10"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch10.branchHint_10"), H("branchHint_10"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Proposed search tree for this restricted problem."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchrows-eq-10"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch10.branchRows_eq_10"), H("branchRows_eq_10"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The displayed rows agree exactly with restriction at input 3 and destination 10."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-10"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch10.branch_10"), H("branch_10"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The restricted replay passes with budget 23 and fuel 15."))), DescribeRole.Theorem))));
}
