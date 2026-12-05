using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.Case63961;

internal sealed class Branch2Document : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact restricted replay for residual case (63,961) with Bob destination 2.", H("Exact restricted replay for residual case (63,961) with Bob destination 2."), Blocks(
            Describe.Lean(DescribeId.Create("branchrows-2"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch2.branchRows_2"), H("branchRows_2"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Residual rows following assignment of Bob input 3 to destination 2."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchhint-2"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch2.branchHint_2"), H("branchHint_2"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Proposed search tree for this restricted problem."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("branchrows-eq-2"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch2.branchRows_eq_2"), H("branchRows_eq_2"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The displayed rows agree exactly with restriction at input 3 and destination 2."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-2"), DeclarationHandle.Create("D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/Case63961/Branch2.branch_2"), H("branch_2"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("The restricted replay passes with budget 23 and fuel 15."))), DescribeRole.Theorem))));
}
