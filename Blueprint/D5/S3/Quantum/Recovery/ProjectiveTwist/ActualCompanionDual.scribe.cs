using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class ActualCompanionDualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal dual readout for the original Fourier companion",
        H("Literal dual readout for the original Fourier companion"), Blocks(
            Describe.Lean(DescribeId.Create("rt-actual-companion-dual-readout"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/ActualCompanionDual.actual_dual_readout"),
                H("The original matrix supplies the exact nonnegative Fourier dual slack"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The calculation uses the actual companion matrix and physical source entries, not the rank of a circulant replacement."))), DescribeRole.Theorem))));
}
