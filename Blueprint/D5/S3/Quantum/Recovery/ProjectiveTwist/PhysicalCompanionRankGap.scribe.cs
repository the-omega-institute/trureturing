using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;
internal sealed class PhysicalCompanionRankGapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Actual two-spinor rank gap against three Fourier modes",
        H("Actual two-spinor rank gap against three Fourier modes"), Blocks(
            Describe.Lean(DescribeId.Create("rt-physical-companion-rank-gap"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalCompanionRankGap.strip_actual_rank_supplier"),
                H("The physical two-spinor Gram has the literal strip rank gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A nonzero witness is constructed from two physical rows and three Fourier modes, without transferring rank through a twirl."))), DescribeRole.Theorem))));
}
