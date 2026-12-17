using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class SkewFiveRankTwoDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four-parameter family of real skew matrices of order five has a direction of rank at most two.",
        H("A low-rank direction in a skew matrix family"),
        Blocks(Describe.Lean(
            DescribeId.Create("nonzero-parameter-rank-at-most-two"),
            DeclarationHandle.Create(
                "D5/S3/LinearAlgebra/Matrix/SkewFiveRankTwo.exists_nonzero_rank_le_two"),
            H("Four real parameters suffice"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let a real linear map send four-dimensional parameter vectors to skew-symmetric " +
                    "matrices of order five. Some nonzero parameter gives a matrix of rank at most two. " +
                    "The map may have a kernel, so the resulting matrix can be zero.")),
                Paragraph(Text(
                    "If every nonzero parameter gave rank four, the corresponding Pfaffian vector " +
                    "would span the kernel. Choose a line that the homogeneous quadratic Pfaffian " +
                    "family misses away from zero. Evaluation on this line identifies the parameter " +
                    "space with its orthogonal complement. Projecting the Pfaffian vector into " +
                    "that complement yields a continuous even tangent field on the three-sphere. " +
                    "A zero of the field contradicts the choice of line."))),
            DescribeRole.Theorem))));
}
