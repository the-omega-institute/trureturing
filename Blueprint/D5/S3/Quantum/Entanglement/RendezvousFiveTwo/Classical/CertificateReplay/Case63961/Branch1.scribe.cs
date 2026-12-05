using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961;

internal sealed class Branch1Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact restricted replay for residual case (63,961) with Bob destination 1.", H("Exact restricted replay for residual case (63,961) with Bob destination 1."), Blocks(
            Describe.Lean(DescribeId.Create("branchrows-1"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch1.branchRows_1"), H("branchRows_1"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Residual rows following assignment of Bob input 3 to destination 1."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchhint-1"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch1.branchHint_1"), H("branchHint_1"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Proposed search tree for this restricted problem."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchrows-eq-1"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch1.branchRows_eq_1"), H("branchRows_eq_1"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The displayed rows agree exactly with restriction at input 3 and destination 1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-1"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch1.branch_1"), H("branch_1"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The restricted replay passes with budget 23 and fuel 15."))), DescribeRole.Theorem))));
}
