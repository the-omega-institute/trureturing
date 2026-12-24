using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedTransitionInnerCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One-sided curvature of the weighted inner depth",
        H("The second derivative of the optimal inner depth jumps at the threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-inner-depth-curvature-jump"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature"
                    + ".weighted_inner_depth_curvature_jump"),
                H("The actual inner-depth slope has unequal one-sided derivatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β at scale one. "
                        + "For δ in a neighborhood of zero, take the inner depth xδ of a minimum of the original "
                        + "weighted cost over 0 < x < v ≤ 1 with outer tolerance γ = α − δ. "
                        + "The derivative of xδ has left and right derivatives at zero. "
                        + "The right value minus the left is C x′₀ > 0, where C is the positive "
                        + "slope of the signed outer root. Thus xδ has no second derivative at zero.")),
                    Paragraph(Text(
                        "With q the signed outer root, subtract the cost at q = 0. "
                        + "The difference factors as q²U − δqV for analytic coefficients U and V "
                        + "near the baseline design. Differentiate in the inner depth and evaluate "
                        + "on the right branch. At the common baseline, put s = 1 − x₀ and "
                        + "D = 4A(x₀) + α(2 − x₀), with A the scale-one inner cost term. "
                        + "Baseline stationarity gives Uₓ = 3D/(2s³) and Vₓ = 3/s². "
                        + "Since Q′(0) = C = s/D, the second derivative of this correction is "
                        + "−3C/s². The common first derivative cancels the other second-order "
                        + "chain-rule terms. Dividing by the positive baseline cost curvature "
                        + "gives the stated jump."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerThreshold")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity"))
        ]));
}
