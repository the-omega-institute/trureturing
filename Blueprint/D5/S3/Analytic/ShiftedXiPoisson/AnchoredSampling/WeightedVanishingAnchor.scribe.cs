using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedVanishingAnchorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The vanishing-anchor limit of the optimal design",
        H("Uniform estimates for the inner sampling ratio and cost"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-vanishing-anchor-estimates"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedVanishingAnchor"
                    + ".weighted_vanishing_anchor_estimates"),
                H("Uniform vanishing-anchor sampling estimates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take positive outer tolerance γ, anchor tolerance γη³ with "
                        + "0 < η ≤ 1/168, and zero inner tolerance. For every 0 < t ≤ 1, "
                        + "an optimal design for the original inverse cost has outer ratio one. "
                        + "Put L = 4(1 + √(1 − t)), B = L(1 − t/4), and let r be the "
                        + "positive cube root of 4/(1 + √(1 − t)). The squared error of "
                        + "the optimal inner ratio divided by η from r is at most 31000η. "
                        + "If m is the optimal cost, the absolute error of (m/γ − L)/η "
                        + "from (3/2)Br is at most 3280η.")),
                    Paragraph(Text(
                        "The endpoint-slice identity isolates the coefficient of the "
                        + "inverse-square anchor term. Its uniform estimate localizes the "
                        + "rescaled inner ratio in a fixed interval. On that interval the "
                        + "rescaled cost differs from its leading profile by at most 3280η. "
                        + "An exact factorization of the profile excess controls the squared "
                        + "distance to its minimizer."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(
                GidRef.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance"))
        ]));
}
