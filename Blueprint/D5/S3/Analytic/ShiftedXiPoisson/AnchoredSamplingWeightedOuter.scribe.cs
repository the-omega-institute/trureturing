using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingWeightedOuterDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Outer depth under separate reading tolerances",
        H("The anchored three-reading Nyman optimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-outer-endpoint-criterion"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter.weighted_outer_endpoint_criterion"),
                H("When an optimal design takes the largest available depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take the original readings at depths zero, tx and ty, with 0 < x < y ≤ 1 "
                        + "and 0 < t ≤ 1. Their deterministic absolute error bounds are α ≥ 0, β > 0, "
                        + "and γ ≥ 0 respectively. Right multiplication of the inverse matrix by "
                        + "diag(α, β, γ) scales its columns by these bounds. For every admissible "
                        + "scale the scaled operator norm attains its minimum. Every minimizer "
                        + "at every scale has y = 1 exactly when α ≤ γ. If γ < α, every minimizer "
                        + "at t = 1 has y < 1.")),
                    Paragraph(Text(
                        "The middle reconstruction row dominates each column in absolute value, "
                        + "so its sum gives the norm of the weighted inverse. After scaling by πt³, its inner-reading "
                        + "term gives the lower bound 3β/[x²(y − x)]. The bound restricts the search "
                        + "to a compact set where x and y − x stay positive, and the scalar row "
                        + "formula is continuous there.")),
                    Paragraph(Text(
                        "For α ≤ γ, fix x/y and increase y. Rationalizing the square roots "
                        + "shows that the rescaled row sum decreases strictly with ty. The "
                        + "additional factor y⁻³ decreases as well, so moving to y = 1 "
                        + "strictly improves any interior outer ratio. For γ < α and t = 1, "
                        + "keep x fixed and set y = 1 − s². The change proportional to s has "
                        + "a strictly negative coefficient and dominates the quadratic terms "
                        + "for an explicit small positive s."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-outer-early-scale"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter.weighted_outer_early_scale"),
                H("The largest available outer depth is optimal at early scales"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the same deterministic error box with α, γ ≥ 0 and β > 0. "
                        + "For each 0 < t ≤ 1/2 and each design 0 < x < y < 1, replacing "
                        + "(x, y) by (x/y, 1) strictly decreases the cost. Consequently every "
                        + "minimizer over 0 < x < y ≤ 1 has outer ratio one.")),
                    Paragraph(Text(
                        "At fixed r = x/y, the numerator separates into the anchor term and "
                        + "the two positive-depth terms. The earlier radial comparison with zero "
                        + "anchor tolerance handles the two positive-depth terms. For the anchor "
                        + "term, subtract at two outer depths a < b ≤ 1/2. Rationalizing bounds the "
                        + "difference of the reciprocal root sums by 1 − r, while the polynomial "
                        + "coefficient gap is at least 6(1 − r). These inequalities give the anchor "
                        + "comparison uniformly as the two positive depths approach one another. "
                        + "The stated interval is a sufficient bound."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingStability")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingUniqueness"))
        ]));
}
