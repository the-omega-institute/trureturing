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
                Blocks(Paragraph(Text("For the exact tetrahedral reading with two child levels, a nonzero axis label specifies the sum of two compressed parent projections minus the support projection. Its restriction to the real support cannot have rank two. The rank-two assumption fixes the ratio between rational squared lengths, contradicting the rational norm calculation."))),
                DescribeRole.Theorem))));
}
