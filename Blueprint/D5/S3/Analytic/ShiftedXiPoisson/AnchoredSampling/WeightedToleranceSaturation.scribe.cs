using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceSaturationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Saturation of the anchor-share crossover at scale one",
        H("Full-tolerance anchor-share comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-saturation"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturation"
                    + ".weighted_anchor_share_saturation"),
                H("The crossover reaches scale one at an exact tolerance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix 0 < η ≤ 1, outer tolerance γ > 0, and sampling scale 0 < t ≤ 1. "
                        + "Every allocation with anchor tolerance γη³p and inner tolerance γη³(1−p) "
                        + "for 0 ≤ p ≤ 1 attains its minimum on the legal design domain. Increasing p "
                        + "strictly decreases the optimal cost. The order of the inner ratios of "
                        + "any two minimizing designs is governed by a tolerance cutoff η*. "
                        + "For η < η* there is one tie scale in (0,1). The inner ratio increases "
                        + "with share below that scale and decreases above it. At η = η* the "
                        + "unique tie occurs at t = 1. Above η* the inner ratio increases with "
                        + "share at every positive scale.")),
                    Paragraph(Text(
                        "On the outer endpoint slice, the derivative of the cost difference vanishes "
                        + "at x = v/(1+v), where t = 4v²(1−v²). The transformed depth preserves the "
                        + "order of the physical ratios, and strict convexity there determines the "
                        + "optimizer order from the common slope. After division by a positive "
                        + "factor, that slope is 1−η³K(v). The function K strictly decreases "
                        + "throughout 0 < v ≤ √(1/2). The cutoff is K(√(1/2))^(−1/3)."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition"))
        ]));
}
