using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceWidthDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First share-width correction for the weighted anchor-share gain",
        H("The order-η coefficient at the attained minima"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-gain-width"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceWidth"
                    + ".weighted_anchor_share_gain_width"),
                H("The correction beyond the midpoint term"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take q, γ > 0, 0 < t ≤ 1 and 0 ≤ p₁ < p₂ ≤ 1. At share pᵢ "
                        + "let mᵢ be the attained minimum on 0 < x < y ≤ 1 with tolerances "
                        + "(qpᵢ, q(1 − pᵢ), γ) at scale t. Put G = (m₁ − m₂)/(q(p₂ − p₁)), "
                        + "η = (q/γ)^(1/3), O = (1 + √(1 − t))/2, A = O − t/4, "
                        + "s = (2/O)^(1/3)η, J = (8 − 2t)t/4 and K = (8 − 2t)O. "
                        + "Let p̄ = (p₁ + p₂)/2 and R = G − J/s − K − 2tA "
                        + "− J(3 + (1 + p̄)t/4)/6. For η ≤ 1/32, the absolute difference "
                        + "between R and s[K + J(h(p̄)² + t²(p₂ − p₁)²/6912)] is at most "
                        + "552η², where h(p) = (3 − (1 + p)t/4)/6.")),
                    Paragraph(Text(
                        "The quadratic contribution from the square-root profile cancels in "
                        + "the normalized stationary numerator. A cubic trial ratio and a lower bound on "
                        + "the divided difference control the depth remainder. Positive lower "
                        + "bounds on the denominators transfer this estimate to the discount. "
                        + "Its order-η coefficient is quadratic in the share, and its exact "
                        + "interval average gives the width term. The optimizer comparisons and "
                        + "repeated bisection preserve the positive share gap as a common "
                        + "factor in the error. The bound includes t = 1."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceMidpoint")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain"))
        ]));
}
