using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceMidpointDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Midpoint correction for the weighted anchor-share gain",
        H("Uniform remainder at finite scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-gain-midpoint"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceMidpoint"
                    + ".weighted_anchor_share_gain_midpoint"),
                H("The midpoint of the two shares determines the bounded correction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take q, γ > 0, 0 < t ≤ 1 and 0 ≤ p₁ < p₂ ≤ 1. At share pᵢ let mᵢ "
                        + "be the attained minimum on 0 < x < y ≤ 1 with tolerances "
                        + "(qpᵢ, q(1 − pᵢ), γ) at scale t. Put G = (m₁ − m₂)/(q(p₂ − p₁)), "
                        + "η = (q/γ)^(1/3), O = (1 + √(1 − t))/2, A = O − t/4, "
                        + "u = (2/O)^(1/3), J = (8 − 2t)t/4 and p̄ = (p₁ + p₂)/2. "
                        + "For η ≤ 1/32, the absolute error after subtracting "
                        + "J/(uη) + (8 − 2t)O + 2tA + J(3 + (1 + p̄)t/4)/6 "
                        + "from G is at most 392η.")),
                    Paragraph(Text(
                        "The second-order expansion at every attained optimum gives y = 1 "
                        + "and a uniform positive lower bound for x/(uη). The reciprocal "
                        + "identity converts the depth remainder to an order-η discount error. "
                        + "The discount center is affine in the share. Testing each optimizer "
                        + "at the other share bounds the difference of minima on every "
                        + "subinterval. The quadratic primitive exactly accounts for the "
                        + "affine term. Repeated bisection sums the local bounds and removes "
                        + "the quadratic error before normalizing by the positive share gap. "
                        + "The estimate includes t = 1 and arbitrarily small positive gaps."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceNearSharp")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover"))
        ]));
}
