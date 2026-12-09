using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedTransitionAttainedValueDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One-sided curvature of the optimal weighted cost",
        H("The attained weighted cost has unequal one-sided second derivatives"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-attained-value-curvature"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAttainedValue"
                    + ".weighted_attained_value_curvature"),
                H("Exact first derivative and one-sided curvatures of the attained cost"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β at scale one. "
                        + "With δ = α − γ, let m(δ) be the original weighted cost "
                        + "of a design that minimizes over 0 < x < v ≤ 1 for δ in a neighborhood "
                        + "of zero. The weighted outer endpoint criterion provides a minimizer at "
                        + "unit scale whenever δ ≤ α. Write x₀ for the baseline inner depth, "
                        + "s = 1 − x₀, and D = 4A(x₀) + α(2 − x₀), where A is the "
                        + "scale-one inner cost term. Let H be the second derivative in the "
                        + "inner depth at the baseline with the outer depth fixed at one. "
                        + "The attained cost is continuously differentiable near zero and "
                        + "m′(0) = −(4 − x₀)/s. The derivative m′ has left derivative "
                        + "−9/(s⁴H) and right derivative −9/(s⁴H) − (4 − x₀)/D at zero. "
                        + "The right derivative is strictly smaller than the left, and both are negative. "
                        + "Thus the attained cost has no two-sided second derivative at zero.")),
                    Paragraph(Text(
                        "Along each analytic branch, freeze its current design while varying the "
                        + "tolerance. The frozen-design cost touches the attained cost from above, "
                        + "so their first derivatives agree. This reduces differentiation to the "
                        + "partial parameter slope of the signed cost. The two branches share "
                        + "the inner-depth slope 3/(s²H). The right branch also has signed-root slope "
                        + "C = s/D, which contributes −(4 − x₀)/D to the right curvature."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic"))
        ]));
}
