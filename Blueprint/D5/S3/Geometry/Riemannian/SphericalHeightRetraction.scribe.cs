using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Riemannian;

internal sealed class SphericalHeightRetractionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Riemannian/SphericalHeightRetraction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp fixed-step height descent on the real unit sphere.",
        H("Normalized tangent steps for the height potential"),
        Blocks(
            Node("step", "The normalized tangent step", "step", DescribeRole.Definition,
                "In a real inner-product space take a height vector p and a unit point x, and set t = ⟨p,x⟩. The height potential is x ↦ ⟨p,x⟩. For any real step size η, the step applies Mathlib's NormedSpace.normalize to the raw point y = (1 + ηt)x − ηp, giving y/‖y‖. The fixed-point, descent and orbit classifications use a unit height axis p."),
            Node("tangent-gradient", "The tangent height gradient", "tangent_gradient", DescribeRole.Theorem,
                "At a unit x the vector p − tx is orthogonal to x. For each w orthogonal to x, its pairing with w is ⟨p,w⟩, the height differential along w. Subtracting η times this tangent gradient from x gives the raw point y."),
            Node("step-geometry", "Exact norm, height, and overlap of the normalized step", "step_geometry", DescribeRole.Theorem,
                "For arbitrary p, unit x, and real η, put q = ‖p‖² − t² and d = √(1 + η²q). The tangent gradient p − tx has squared norm q and is orthogonal to x, so the raw step has norm d ≥ 1. The normalized point has unit norm, height (t − ηq)/d, and inner product 1/d with x. When p is unit, q = 1 − t²."),
            Node("step-fixed-iff", "Exactly which unit points are fixed", "step_fixed_iff", DescribeRole.Theorem,
                "For a unit height axis p, a unit point x, and any real step size η, the normalized step fixes x exactly when η = 0, x = p, or x = −p. In each case the raw point is x and normalization leaves it unchanged. At a nonpolar point q > 0, so a nonzero step has d > 1 and overlap 1/d < 1 with x. The north and south poles have heights 1 and −1."),
            Node("height-descends", "Strict descent through the step size two", "height_descends", DescribeRole.Theorem,
                "For unit p and a nonpolar unit x, −1 < t < 1 and q > 0. Rationalizing d − 1 gives the height drop ηq(d + 1 + ηt)/(d(d + 1)). For 0 < η ≤ 2, the factor d + 1 + ηt is at least 2 + ηt, which is strictly positive because t > −1. Equality of heights in this step range occurs only at the poles."),
            Node("critical-height", "The critical height", "criticalHeight", DescribeRole.Definition,
                "For η > 2 the critical height is c = −(1 + √(1 + 2η²))/(2η). It satisfies −1 < c < 0 and d(c) = −(1 + ηc), where d(t) = √(1 + η²(1 − t²)). The negative root of 2(ηc)² + 2ηc = η² satisfies the required sign, so taking the square root recovers this equality."),
            Node("height-comparison", "Ascent and descent across the critical latitude", "height_comparison", DescribeRole.Theorem,
                "For unit p, η > 2, and a nonpolar unit point, the factor d(t) + 1 + ηt increases strictly up to t = 0 because d(t) is nondecreasing on [−1,0]. It vanishes at c and is positive for t ≥ 0. Thus the new height exceeds t for t < c, equals t at c, and is smaller for t > c."),
            Node("step-at-critical", "Reflection on the critical latitude", "step_at_critical", DescribeRole.Theorem,
                "For unit p and η > 2, the step sends each unit point x of height c to 2cp − x. In the decomposition x = cp + v with v orthogonal to p, the axial component stays fixed and the transverse component changes to −v."),
            Node("two-cycle-height", "Exactly which unit points have period two", "two_cycle_iff", DescribeRole.Theorem,
                "For unit p, unit x, and η > 0, the step sends x to a distinct point and returns to x on the second application exactly when η > 2 and t = c. In a two-cycle, symmetry of the mutual inner product makes the two normalization factors equal. Their squares give equal q, and subtracting the height equations gives equal heights. The fixed poles and strict descent then leave only the critical latitude above step size two. Conversely, the critical latitude is preserved and the step negates its nonzero transverse component, so the first step changes x and the second restores it."),
            Node("critical-two-cycle", "An explicit period-two orbit", "critical_two_cycle", DescribeRole.Theorem,
                "For unit p and η > 2, let u be any unit vector orthogonal to p and write a = √(1 − c²). The two unit points cp + au and cp − au both have height c and are distinct since a > 0. At height c the transverse coefficient (1 + ηc)/d(c) is −1. The height stays at c, so the step exchanges these points."),
            Node("universal-descent-iff", "Universal strict descent, including the two-point sphere", "universal_descent_iff", DescribeRole.Theorem,
                "For unit p and η > 0, strict descent holds at every nonpolar unit point exactly when η ≤ 2 or there is no unit direction orthogonal to p. A nonpolar unit point has a nonzero transverse component, which can be normalized to such a direction. Without one, the sphere consists of the two fixed poles. With one, every η > 2 admits the displayed orbit of distinct points at equal height.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Prefix + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            role);
}
