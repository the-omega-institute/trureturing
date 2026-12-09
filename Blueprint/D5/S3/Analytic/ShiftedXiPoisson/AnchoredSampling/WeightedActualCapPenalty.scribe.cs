using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedActualCapPenaltyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cost of the actual outer-root displacement",
        H("A uniform expansion at the weighted transition"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-actual-cap-penalty"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedActualCapPenalty"
                    + ".weighted_actual_cap_penalty"),
                H("Penalty on the actual clipping scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β. For every "
                        + "0 < t ≤ 1 and δ ≤ α, choose a minimizing design (x,v) for the original "
                        + "weighted cost over 0 < x < v ≤ 1 at outer tolerance α − δ. Write "
                        + "mₜ(δ) for its attained value and q(δ) = √(1 − v₁(δ)) for its outer root "
                        + "at scale one. Let x₀ be the inner depth at (1,0). Put s = 1 − x₀, "
                        + "D = 4A(x₀) + α(2 − x₀), C = s/D and K = (4 − x₀)D/s², "
                        + "where A is the scale-one inner cost function.")),
                    Paragraph(Text(
                        "Write d = max(√(1 − t) − q(δ),0) and δ₋ = max(−δ,0). "
                        + "As (t,δ) approaches (1,0) within the legal domain, "
                        + "mₜ(δ)/t³ − m₁(δ) equals (K/2)d² + KCδ₋d "
                        + "with remainder o(d² + δ₋d). The remainder bound includes "
                        + "d = 0, where the two normalized values are equal.")),
                    Paragraph(Text(
                        "Both normalized values come from the same reduced cost at outer "
                        + "roots q and q + d. Its derivative at q vanishes for small positive δ. "
                        + "For δ ≤ 0 the scale-one root is q = 0. There the derivative of the "
                        + "analytic extension in the root variable is δ₋ times (4 − x)/(1 − x) "
                        + "at the optimizing inner depth x. The extension agrees with the reduced "
                        + "cost at nearby legal nonnegative roots. The coefficient tends to KC. "
                        + "Taylor's formula on the segment "
                        + "between the two actual roots gives the quadratic term and the "
                        + "uniform error bound."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/Asymptotics/StationarySliceTaylor")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedQuadraticCapPenalty")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedMovingScalePenalty"))
        ]));
}
