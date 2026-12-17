using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceCrossoverDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The change of direction of the inner sampling ratio under a tolerance transfer",
        H("Exact crossover for the anchor share"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-crossover"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover"
                    + ".weighted_anchor_share_crossover"),
                H("A share-independent threshold for the inner sampling ratio"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "There is a function T of the total-tolerance parameter with T(η) in (0,1] "
                        + "for 0 < η ≤ 1/32. Fix such an η, γ > 0, a scale 0 < t ≤ 1, and shares "
                        + "0 ≤ p₁ < p₂ ≤ 1. Allocation i has anchor and inner tolerances γη³pᵢ "
                        + "and γη³(1−pᵢ). For any legal minimizing designs under the two allocations, "
                        + "write xᵢ for their inner ratios and mᵢ for their original inverse costs. "
                        + "Then m₂ < m₁. The relations x₂ < x₁, x₂ = x₁ and x₂ > x₁ hold exactly "
                        + "when t > T(η), t = T(η) and t < T(η), respectively. "
                        + "As η tends to zero from above, T(η)/η² tends to 4·2^(2/3).")),
                    Paragraph(Text(
                        "On the outer endpoint slice the cost difference is proportional to the share "
                        + "difference and strictly positive. Its inner-ratio derivative changes sign once. "
                        + "The minimizing ratios lie in a common strictly convex interval. At the sign "
                        + "change every share has the same cost derivative. The scale parametrization "
                        + "reduces its zero to a strictly decreasing scalar equation, and the cleared "
                        + "equation has a continuous numerator at the vanishing-tolerance limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion"))
        ]));
}
