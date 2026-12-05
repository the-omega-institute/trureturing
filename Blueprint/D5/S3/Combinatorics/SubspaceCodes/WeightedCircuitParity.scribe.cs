using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;
internal sealed class WeightedCircuitParityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-restricted antichain bounds for weighted circuit Walsh response and deletion loss.",
        H("Weighted circuit parity and deletion loss"),
        Blocks(
            Describe.Lean(DescribeId.Create("weighted-pair-parity-trapezoid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.pairParity_trapezoid"),
                H("Fold two weighted signs into one bounded trapezoid"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Averaging the signed pair isolates an exact piecewise linear function with plateau at the smaller weight, declining to zero outside the summed-weight support."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-cube-parity-discard"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WeightedCircuitParity.weightedCubeParityDiscard"),
                H("Control Walsh response and deletion loss by parity rank"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The independent deletion loss is nonnegative, bounded by the signed-pair trapezoid, and their sum is bounded by the smaller weight. Among subsets of the chosen parity, positive support is an antichain, so the Lubell-Yamamoto-Meshalkin inequality uses only the largest binomial level of that parity. The displayed bound uses unnormalized finite sums."))),
                DescribeRole.Theorem))));
}
