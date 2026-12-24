using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedOuterOnlyInfimumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The infimum with only outer-reading uncertainty",
        H("Nonattainment and convergence of sampling ratios"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-outer-only-infimum"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterOnlyInfimum"
                    + ".weighted_outer_only_infimum"),
                H("Exact infimum and the limit of minimizing designs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At any fixed scale 0 < t ≤ 1 with outer tolerance γ > 0 and both "
                        + "other tolerances zero, the original inverse cost has infimum "
                        + "L = 4γ(1 + √(1 − t)) over 0 < x < y ≤ 1. Every legal pair has "
                        + "strictly higher cost. A sequence of legal designs has costs "
                        + "converging to L exactly when its ratios converge to (0,1).")),
                    Paragraph(Text(
                        "The scalar inverse-cost identity separates the fixed-y limit "
                        + "from the extra cost at x > 0. The excess over L is at least "
                        + "L times the sum of three times the outer shortfall and three "
                        + "quarters of the inner ratio. This controls both coordinates "
                        + "for every legal design. The scalar expression is continuous "
                        + "at (0,1), so legal designs approaching that boundary realize the limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter"))
        ]));
}
