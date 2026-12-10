using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedQuadraticCapPenaltyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fourth-order cost of a moving cap",
        H("Quadratic offsets at the weighted transition"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-quartic-moving-cap"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty"
                    + ".weighted_quartic_moving_cap"),
                H("Fourth-order penalty on a quadratic cap offset"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β. For every "
                        + "0 < t ≤ 1 and δ ≤ α, choose a minimizing design (x,v) for the original "
                        + "weighted cost at outer tolerance γ = α − δ over 0 < x < v ≤ 1, "
                        + "and write mₜ(δ) for its value. Let x₀ be the inner depth at (t,δ) = (1,0), "
                        + "set s = 1 − x₀ and D = 4A(x₀) + α(2 − x₀), where A is the "
                        + "scale-one inner cost term. Put C = s/D and K = (4 − x₀)D/s². "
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
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootSecondOrder")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionAnalytic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionQuadratic")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/Asymptotics/StationarySliceTaylor")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter"))
        ]));
}
