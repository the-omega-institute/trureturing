using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilSmoothCorrelationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact smooth correlation error and its right-half-plane bounds.",
        H("Dencil's smooth correlation error"),
        Blocks(
            Paragraph(Text(
                "Use the smooth term C of Section 20.1 of arXiv:2612.04540v1. "
                + "Write k = n−2, r = exp(−iu), x = −cos u, d = (k+1)/(k+1+t), "
                + "and ε = (1−t)/k. The principal limiting profile L is (1+r)^(t−1). "
                + "Write I, W, and T for radial integration with weights 1, 1−s, and s.")),
            Describe.Lean(
                DescribeId.Create("dencil-smooth-correlation-error-decomposition"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilSmoothCorrelation."
                    + "normalizedBetaSmoothCorrelation_sub_limiting_eq"),
                H("Exact smooth error"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For 0 < t < 1, k > 0, 0 < u < π, and cos u ≥ 0, "
                    + "the difference C − d C∞ is minus the imaginary part of "
                    + "rTη + t(Iη conj(Wg) + d IL conj(Wη)) + td(d−1) IL conj(WL), "
                    + "divided by sin u, where η = g − dL. The radial antiderivatives of L "
                    + "identify its correlation with the principal binomial correlation at θ = π−u, "
                    + "whose beta-integral formula gives C∞."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-smooth-correlation-error-interval-bounds"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilSmoothCorrelation."
                    + "abs_normalizedBetaSmoothCorrelation_sub_limiting_lt"),
                H("Bounds on two real intervals"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For 0 < t < 1, 0 < u < π, and n ≥ 155, the absolute error is strictly less than 37ε/25 on "
                    + "[−3/4,−1/2] and 9ε/5 on [−1/2,0]. The first interval splits at x = −5/8. The radial estimates use "
                    + "Re r ≥ 5/8 or Re r ≥ 1/2 there, and Re r ≥ 0 on the second interval. They also use "
                    + "the bound |IL conj(WL) − 1/2| ≤ 5(1−t)/12. "
                    + "Subtracting 1/2 leaves the imaginary part unchanged."))), DescribeRole.Theorem))));
}
