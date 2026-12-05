using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961;

internal sealed class Branch7Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact restricted replay for residual case (63,961) with Bob destination 7.", H("Exact restricted replay for residual case (63,961) with Bob destination 7."), Blocks(
            Describe.Lean(DescribeId.Create("branchrows-7"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch7.branchRows_7"), H("branchRows_7"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Residual rows following assignment of Bob input 3 to destination 7."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchhint-7"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch7.branchHint_7"), H("branchHint_7"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Proposed search tree for this restricted problem."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchrows-eq-7"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch7.branchRows_eq_7"), H("branchRows_eq_7"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The displayed rows agree exactly with restriction at input 3 and destination 7."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-7"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch7.branch_7"), H("branch_7"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The restricted replay passes with budget 23 and fuel 15."))), DescribeRole.Theorem))));
}
