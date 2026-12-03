using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class AnchoredSamplingWeightedTransitionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weighted outer-depth transition",
        H("The anchored three-reading Nyman optimum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-outer-unique-transition"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition.weighted_outer_unique_transition"),
                H("The unique design and its outer depth under a scale cap"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For the original error box with α, γ ≥ 0 and β > 0, there is exactly one "
                        + "optimal pair 0 < x < y ≤ 1 for every scale 0 < t ≤ 1. Write v* for the "
                        + "outer depth in the scale-one design. The actual outer depth at scale t "
                        + "is ty = min(t, v*). The earlier boundary results give v* = 1 if α ≤ γ "
                        + "and 1/2 ≤ v* < 1 if γ < α. The formula determines the transition in "
                        + "terms of the unit-scale optimizer, whose value still needs to be found.")),
                    Paragraph(Text(
                        "Write the actual positive depths as a(2 − a) and b(2 − b), with "
                        + "0 < a < b ≤ 1. The node difference becomes (b − a)(2 − a − b). "
                        + "The middle reconstruction row gives an exact positive sum after dividing "
                        + "the weighted cost by t³. Each positive quotient has convex logarithm "
                        + "before multiplication by its tolerance. The inner-tolerance term "
                        + "is strictly convex because its reciprocal "
                        + "factors a and b − a distinguish the two coordinates. For the mixed "
                        + "anchor numerator, its logarithm is the increasing convex function "
                        + "log(8/3 + r²) on the range of an affine Euclidean norm r.")),
                    Paragraph(Text(
                        "The cap confines the transformed design to a nested triangle. When the "
                        + "scale-one optimizer is feasible, uniqueness keeps the same design. "
                        + "Otherwise any design strictly below the cap can move toward that optimizer "
                        + "until its outer coordinate reaches the cap, decreasing the cost by strict convexity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-outer-quadratic-gap"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition.weighted_outer_quadratic_gap"),
                H("The quadratic gap below the endpoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix positive anchor and inner tolerances α and β. Set γ = α − δ for "
                        + "δ in [0, α]. Let (xδ, vδ) be the scale-one optimizer and x₀ the inner "
                        + "depth at δ = 0. Write A₀ = (α + β)(1 + √(1 − x₀))/(2x₀²) − α/(4x₀). "
                        + "Then C = (1 − x₀)/(4A₀ + α(2 − x₀)) is positive. As δ tends to zero "
                        + "from above, √(1 − vδ)/δ tends to C and (1 − vδ)/δ² tends to C².")),
                    Paragraph(Text(
                        "In the square-root coordinates the costs depend affinely on δ. A small "
                        + "sphere about the baseline optimizer intersects the design triangle in a "
                        + "compact set. Strict minimization separates its cost from the center. "
                        + "This separation survives a small perturbation since the coefficient of "
                        + "δ is bounded on the sphere. Convexity forces every perturbed optimizer "
                        + "to stay inside the sphere, so the optimal designs converge.")),
                    Paragraph(Text(
                        "For δ > 0 the outer optimum is interior. Set q = √(1 − vδ) and "
                        + "express the middle-row cost at fixed inner depth as a rational function "
                        + "of q. Its zero derivative gives q times a continuous factor equal to "
                        + "δ times another continuous factor. At the limiting design the two "
                        + "factors are (4A₀ + α(2 − x₀))/2 and (1 − x₀)/2. Dividing gives "
                        + "the root limit, and squaring gives the depth limit. The coefficient "
                        + "uses the baseline optimizer of the same deterministic three-reading model."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter"))
        ]));
}
