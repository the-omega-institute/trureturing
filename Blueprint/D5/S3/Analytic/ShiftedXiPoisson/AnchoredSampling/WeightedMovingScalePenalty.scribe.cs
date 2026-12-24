using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedMovingScalePenaltyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cost penalty of the moving scale cap",
        H("Joint expansion at the weighted transition"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-moving-scale-penalty"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty"
                    + ".weighted_moving_scale_penalty"),
                H("Quadratic cost penalty with a joint remainder"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β. Put δ = α − γ "
                        + "and let mₜ(δ) be the original weighted cost minimized over 0 < x < v ≤ 1. "
                        + "Let x₀ be the optimal inner depth at (t,δ) = (1,0), s = 1 − x₀, "
                        + "and D = 4A(x₀) + α(2 − x₀), where A is the scale-one inner cost term. "
                        + "Write C = s/D, K = (4 − x₀)D/s² and r = √(1 − t). "
                        + "As (t,δ) tends to (1,0) within 0 < t ≤ 1 and δ ≤ α, the difference "
                        + "mₜ(δ)/t³ − m₁(δ) equals K/2 times "
                        + "[max(r − Cδ,0)² − max(−Cδ,0)²], up to o((r + |δ|)²).")),
                    Paragraph(Text(
                        "The physical depths (tx,tv) turn the normalized cost into the "
                        + "scale-one cost with outer depth capped at t. The exact clipping "
                        + "theorem sets the capped outer root to the maximum of r and the "
                        + "unit-scale outer root. The inner stationary branch minimizes each "
                        + "fixed-root slice by convexity in the physical depth coordinate "
                        + "1 − √(1 − tx). Testing each slice with the other slice's minimizer "
                        + "bounds the reduced cost difference on both sides. The signed cost "
                        + "factorization controls both bounds by the same continuous quadratic "
                        + "and mixed coefficients. Completing the square gives the stated profile.")),
                    Paragraph(Text(
                        "At t = 1 the cost difference vanishes exactly. At δ = 0 it has "
                        + "leading term K(1 − t)/2. For δ > 0 the leading profile is zero "
                        + "when r ≤ Cδ. Exact activity is decided by comparison with the actual "
                        + "unit-scale outer root."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature"))
        ]));
}
