using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class WeightedStationarySkewRiskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted stationary skew recovery", H("Actual nonreversible shared-row recovery gate"), Blocks(
            Describe.Lean(DescribeId.Create("actual-weighted-perturbation-row"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_weighted_perturbation_row"),
                H("Exact shared-row probability gate from weighted centered moments"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a weighted positive perturbation with a lower matrix-entry floor, exact linear first moment and dominated quadratic second moment imply an exact reciprocal inequality. Normalizing the original source probability by the stationary weights and applying finite Cauchy-Schwarz gives the actual full rowProbability gate for arbitrary source and destination probabilities."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-three-label-nonreversible-row"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/WeightedStationarySkewRisk.actual_three_label_nonreversible_row"),
                H("Literal three-label skew circulation satisfies all shared-row tests"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the displayed exact rational stationary-weight and risk boxes, the concrete three-label skew circulation gives entrywise nonnegative physical shared routes, exact residual shared column sums and all full probability row tests. The finite cubic/skew weighted moment identities discharge the general perturbation certificate. The secular root, private singleton completion, all-CPTP optimum and obstruction to every diagonally symmetrizable optimal route remain separate written mathematics."))), DescribeRole.Theorem))));
}
