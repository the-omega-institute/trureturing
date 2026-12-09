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
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-quartic-moving-cap"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty"
                    + ".weighted_quartic_moving_cap"),
                H("Fourth-order penalty on a quadratic cap offset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β. For every "
                        + "0 < t ≤ 1 and δ ≤ α, choose a minimizing design (x,v) for the original "
                        + "weighted cost at outer tolerance γ = α − δ over 0 < x < v ≤ 1, "
                        + "and write mₜ(δ) for its value. Keep x₀, s, D, C and K as above. "
                        + "Put E = 2s(2s + 1)/D². For any fixed real offset λ set "
                        + "r(δ) = Cδ + λδ² and t(δ) = 1 − r(δ)². As δ tends to zero "
                        + "from above, the quotient [m at scale t(δ), divided by t(δ)³, minus m₁(δ)]/δ⁴ "
                        + "tends to (K/2) max(λ − E,0)².")),
                    Paragraph(Text(
                        "The scaled cost is the reduced scale-one cost at the clipped outer "
                        + "root. If q is the unit-scale outer root, the shift of that root "
                        + "is d = max(r − q,0). The positive second-order coefficient of q gives "
                        + "d/δ² → max(λ − E,0). The reduced cost is stationary at q for small "
                        + "positive δ. Its baseline quadratic coefficient is K/2, so the "
                        + "stationary-slice remainder is o(d²), including where d is zero. "
                        + "At λ = E the fourth-order limit is zero. Eventual clipping there "
                        + "requires a sharper comparison of the two roots."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/Asymptotics/StationarySliceTaylor")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionOuterRegularity")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature"))
        ]));
}
