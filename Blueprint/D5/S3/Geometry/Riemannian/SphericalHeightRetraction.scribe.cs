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
                "In a real inner-product space take unit vectors p and x and set t = ⟨p,x⟩. The height potential is x ↦ ⟨p,x⟩. For a real step size η, step normalizes the raw point y = (1 + ηt)x − ηp by multiplying by its reciprocal norm."),
            Node("tangent-gradient", "The tangent height gradient", "tangent_gradient", DescribeRole.Theorem,
                "At a unit x the vector p − tx is orthogonal to x. For each w orthogonal to x, its pairing with w is ⟨p,w⟩, the height differential along w. Subtracting η times this tangent gradient from x gives the raw point y."),
            Node("step-geometry", "Positive normalization and exact height", "step_geometry", DescribeRole.Theorem,
                "Put q = 1 − t² and d = √(1 + η²q). Cauchy–Schwarz gives q ≥ 0. The tangent gradient has squared norm q and is orthogonal to x, so the raw norm is d ≥ 1. The normalized point has unit norm and height (t − ηq)/d. Its inner product with x is 1/d."),
            Node("step-poles", "The fixed poles", "step_poles", DescribeRole.Theorem,
                "At x = p and x = −p the tangent gradient vanishes. Both poles are fixed for every real step size."),
            Node("height-descends", "Strict descent through the step size two", "height_descends", DescribeRole.Theorem,
                "For a nonpolar x, −1 < t < 1 and q > 0. Rationalizing d − 1 gives the height drop ηq(d + 1 + ηt)/(d(d + 1)). For 0 < η ≤ 2, the factor d + 1 + ηt is at least 2 + ηt, which is strictly positive because t > −1. Equality of heights in this step range occurs only at the poles."),
            Node("critical-height", "The critical height", "criticalHeight", DescribeRole.Definition,
                "For η > 2 the critical height is c = −(1 + √(1 + 2η²))/(2η). It satisfies −1 < c < 0 and d(c) = −(1 + ηc), where d(t) = √(1 + η²(1 − t²)). The negative root of 2(ηc)² + 2ηc = η² satisfies the required sign, so taking the square root recovers this equality."),
            Node("height-comparison", "Ascent and descent across the critical latitude", "height_comparison", DescribeRole.Theorem,
                "For η > 2 and a nonpolar point, the factor d(t) + 1 + ηt increases strictly up to t = 0 because d(t) is nondecreasing on [−1,0]. It vanishes at c and is positive for t ≥ 0. Thus the new height exceeds t for t < c, equals t at c, and is smaller for t > c."),
            Node("step-at-critical", "Reflection on the critical latitude", "step_at_critical", DescribeRole.Theorem,
                "On the latitude of height c the step sends x to 2cp − x. In the decomposition x = cp + v with v orthogonal to p, the axial component stays fixed and the transverse component changes to −v."),
            Node("two-cycle-height", "The height of every genuine two-cycle", "two_cycle_height", DescribeRole.Theorem,
                "If two distinct points exchange, symmetry of their mutual inner product forces the two normalization factors d to coincide. Their squared factors give the same q, since η > 0. Subtracting the two height equations gives (d + 1) times their height difference equal to zero. The heights coincide, so strict descent excludes η ≤ 2 and the height comparison forces both heights to be c."),
            Node("critical-two-cycle", "An explicit period-two orbit", "critical_two_cycle", DescribeRole.Theorem,
                "Let u be a unit vector orthogonal to p and write a = √(1 − c²). The two unit points cp + au and cp − au both have height c and are distinct since a > 0. At height c the transverse coefficient (1 + ηc)/d(c) is −1. The height stays at c, so the step exchanges these points."),
            Node("universal-descent-iff", "The sharp universal descent interval", "universal_descent_iff", DescribeRole.Theorem,
                "When p has an orthogonal unit direction, a positive η gives strict descent at every nonpolar point exactly when η ≤ 2. Every larger η admits the displayed two-cycle at equal height. The orthogonal direction is needed for sharpness in this form because a one-dimensional sphere has only its two poles.")),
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
