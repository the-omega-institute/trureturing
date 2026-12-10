using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.RetainedChildReadout.UnboundedChild.TetrahedralRational;

internal sealed class RankTwoAxisObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The obstruction to a rank-two axis",
        H("The obstruction to a rank-two axis"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tetrahedral-rational-rank-two-axis"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralRational/RankTwoAxisObstruction.physical_rank_two_axis_is_impossible"),
                H("The obstruction to a rank-two axis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take a symmetric rational matrix with two child levels and the exact tetrahedral reading. Let a symmetric idempotent projection fix that matrix on both sides. Compress each parent selector with the projection and rescale by four, obtaining symmetric idempotents commuting with the density. For a nonzero axis label, subtract the support projection from the corresponding pair of positive parent projections. Assume that the axis is symmetric, supported on both sides and commutes with the density. Its first and second moments on the real support, weighted by the square of the density, are zero and nonzero respectively. The restricted axis cannot have rank two. That rank and the two moments bound the cross-block rank by one. The reading fixes the block-energy ratio at one third, which is impossible for the resulting rational rank-one block."))),
                DescribeRole.Theorem))));
}
