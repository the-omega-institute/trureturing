using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceExpansionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Small total tolerance with a variable anchor share",
        H("Uniform second-order sampling laws"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-tolerance-expansion"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion"
                    + ".weighted_tolerance_expansion"),
                H("Uniform quadratic expansions for the optimal ratio and cost"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix γ > 0 and take 0 < η ≤ 1/32, 0 < t ≤ 1 and 0 ≤ p ≤ 1. "
                        + "The anchor and inner tolerances are γη³p and γη³(1−p). Every legal "
                        + "minimizer of the original inverse cost has outer ratio one. "
                        + "Write x for its inner ratio and m for its cost. Put L = 4(1+√(1−t)), "
                        + "B = L(1−t/4), r = (4/(1+√(1−t)))^(1/3), and a = 1−(1+p)t/4. "
                        + "With k = r²(a−4)/6 and w = Br²(1+a/2), the absolute errors "
                        + "in x = rη+kη² and m/γ = L+(3/2)Brη+wη² are at most "
                        + "182η³ and 1546η³, respectively. At fixed positive t, increasing p by Δp decreases "
                        + "the two quadratic coefficients by r²tΔp/24 and Br²tΔp/8.")),
                    Paragraph(Text(
                        "The exact inverse cost on the outer endpoint has a common inverse-square "
                        + "term for both allocations. A comparison with inner ratio η localizes "
                        + "the minimizing ratio divided by η. Clearing the derivative denominator "
                        + "leaves a cubic equation with bounded remainder coefficients. "
                        + "The leading cost profile has a quadratic gap at its minimizer, which "
                        + "controls the value error on the same interval."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance"))
        ]));
}
