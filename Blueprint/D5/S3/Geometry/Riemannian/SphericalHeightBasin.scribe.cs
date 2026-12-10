using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Riemannian;

internal sealed class SphericalHeightBasinDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Riemannian/SphericalHeightBasin.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact angular dynamics and forward convergence for normalized spherical height descent.",
        H("Forward basins of the normalized spherical height step"),
        Blocks(
            Node("turning", "Turning angle", "turning", DescribeRole.Definition,
                "For a real step size η and signed angle r, A(r) = arctan(η sin r)."),
            Node("radial-step", "Unsigned radial update", "radialStep", DescribeRole.Definition,
                "The unsigned update is G(r) = |r − A(r)|."),
            Node("meridian", "Signed meridian coordinates", "meridian", DescribeRole.Definition,
                "For vectors p and u and real r, the meridian point is −cos(r)p + sin(r)u."),
            Node("radius", "Angular distance to the south pole", "radius", DescribeRole.Definition,
                "The radius of x is arccos(−⟨p,x⟩)."),
            Node("reversal-radius", "Reversal boundary", "reversalRadius", DescribeRole.Definition,
                "For η > 1 the reversing interval ends at arccos(1/η)."),
            Node("step-meridian", "Exact signed meridian update", "step_meridian", DescribeRole.Theorem,
                "For orthogonal unit p and u and all real η and r, the frozen normalized step sends the meridian point at r to the meridian point at r − A(r). The frozen norm formula gives the normalization factor √(1 + (η sin r)²), and the sine and cosine subtraction formulas give both coefficients."),
            Node("exists-meridian", "Transverse direction of every nonpolar start", "exists_meridian", DescribeRole.Theorem,
                "Every unit x distinct from both unit poles has radius strictly between zero and π and admits an orthogonal unit direction u with x = −cos(r)p + sin(r)u. The direction is obtained by normalizing x − ⟨p,x⟩p, so this construction applies in every real inner-product space admitting the given point."),
            Node("radius-step", "Exact radius recurrence", "radius_step", DescribeRole.Theorem,
                "For a unit axis and point and nonnegative step size, the radius after one normalized step is G of the old radius. This includes both fixed poles."),
            Node("radial-drop", "Strict radial descent through step size two", "radialStep_lt_self", DescribeRole.Theorem,
                "For 0 < η ≤ 2 and 0 < r < π, the turn is positive and strictly less than 2r by the sine and arctangent bounds. Hence G(r) < r."),
            Node("reversal-criterion", "Exact reversing interval", "turning_gt_radius_iff", DescribeRole.Theorem,
                "For η > 1 and radius in (0,π), A(r) > r exactly when r < arccos(1/η). Below π/2 tangent is strictly ordered, and comparing η sin r with tan r reduces to comparing cos r with 1/η. At and above π/2 the turn is smaller than r."),
            Node("inner-invariant", "Invariant reversing interval", "radialStep_inner", DescribeRole.Theorem,
                "When η > 1 and 0 < r < arccos(1/η), G(r) = A(r) − r lies strictly inside the same open interval. The turning function increases up to its value r₀ at the endpoint r₀."),
            Node("radial-convergence", "Radial convergence for small steps", "radial_tendsto_zero", DescribeRole.Theorem,
                "For 0 < η ≤ 2 and r in [0,π), repeated G updates converge to zero. The sequence decreases weakly, is bounded below, and its limit is fixed by continuity. Strict radial descent excludes every positive limit below π."),
            Node("south-convergence", "Norm convergence to the south pole", "tendsto_south", DescribeRole.Theorem,
                "For 0 < η ≤ 2, every unit start other than the north pole converges to −p in the ambient norm. The distance of a unit iterate to −p equals √(2 − 2 cos r), which tends to zero."),
            Node("outer-step", "Outer branch", "outerStep", DescribeRole.Definition,
                "The outer branch is H(r) = r − A(r)."),
            Node("outer-bijection", "Increasing bijection on the outer interval", "outerStep_bijective", DescribeRole.Theorem,
                "For η > 1, H is strictly increasing on [r₀,π] and maps that interval bijectively onto [0,π]. Its derivative is 1 − η cos r/(1 + (η sin r)²), positive on the interior because cos r < 1/η. Continuity and the endpoint values give surjectivity."),
            Node("arrival-radius", "Inverse-branch arrival latitudes", "arrivalRadius", DescribeRole.Definition,
                "Set b₀ = 0 and recursively take bₖ₊₁ to be the inverse image of bₖ under H on [r₀,π]. Mathlib's invFunOn specifies this inverse on the image."),
            Node("arrival-increases", "Exceptional latitudes increase to the north pole", "arrivalRadius_increases", DescribeRole.Theorem,
                "For η > 1 the sequence b is strictly increasing and tends to π. Its terms are below π, and the positive turn on the outer interval gives bₖ < bₖ₊₁. Continuity makes its limit a fixed point of H. The limit is positive, so the only possible limit is π."),
            Node("radius-cover", "Exhaustion by arrival latitudes and intervening bands", "arrivalRadius_cover", DescribeRole.Theorem,
                "For η > 1 any radius in [0,π) is either some bₖ or lies strictly between bₖ and bₖ₊₁. Take the least index whose radius exceeds the given radius."),
            Node("first-inner-entry", "Exact entry time and forward invariance", "first_inner_entry", DescribeRole.Theorem,
                "For η > 1, starting in (bₖ,bₖ₊₁) gives radius strictly above r₀ at every time n < k and radius in (0,r₀) at every time k+n. This follows by mapping each outer band to its predecessor and then applying inner invariance."),
            Node("first-south-radius", "Exact first arrival time in radius", "first_south_radius_iff", DescribeRole.Theorem,
                "For η > 1 and radius in [0,π), the first radius-zero iterate is exactly k if and only if the starting radius is bₖ. A start in an intervening band cannot reach zero, since its later orbit remains in the open reversing interval."),
            Node("first-south", "Exact first arrival at the actual south pole", "first_south_iff", DescribeRole.Theorem,
                "For unit p and x with x distinct from p and η > 1, the first iterate equal to −p has index k exactly when the initial radius is bₖ. The radius is zero exactly at −p and the scalar recurrence holds along the full vector orbit."),
            Node("critical-radius", "Radius of the critical latitude", "criticalRadius", DescribeRole.Definition,
                "The critical radius is q = arccos(−criticalHeight η)."),
            Node("inner-critical-limit", "Supercritical convergence inside the reversing band", "inner_tendsto_critical", DescribeRole.Theorem,
                "For an orthogonal unit pair p,u, η > 2 and 0 < r < r₀, the radial orbit converges to q. The frozen critical two-cycle gives A(q) = 2q and 2q < r₀. The frozen height comparison gives the sign of G(r) − r according to r relative to q. Since A is strictly increasing on the inner interval, the distance to q strictly decreases except at q. If a radius ever lies below q, its distance confines the remaining orbit to a compact subinterval of (0,r₀). Otherwise radii are weakly decreasing and bounded below by q. Compactness and continuity force the limiting distance to zero."),
            Node("two-cycle-limits", "Exact even and odd limits on the starting meridian", "tendsto_two_cycle", DescribeRole.Theorem,
                "For orthogonal unit p,u, η > 2 and radius in (bₖ,bₖ₊₁), the meridian direction is preserved until time k and reverses at each subsequent step. Put c = criticalHeight η and w = (−1)ᵏ√(1−c²)u. Even iterates converge in norm to cp+w and odd iterates to cp−w."),
            Node("supercritical-basin", "Complete supercritical basin classification", "supercritical_basin", DescribeRole.Theorem,
                "For η > 2 and unit p,x with x distinct from p, either the initial radius is bₖ and first arrival at −p is exactly k, or it lies in (bₖ,bₖ₊₁). In the latter case the theorem constructs the initial orthogonal unit direction, certifies first entry at k and subsequent confinement, establishes radial convergence to q and gives the two parity limits with transverse sign (−1)ᵏ. The two polar starts are covered by the frozen fixed-point theorem."),
            Paragraph(Text("The normalized tangent recursion and its turning angle appear for scale-invariant losses in Graldi–Orvieto–Koloskova, arXiv:2611.29579v1, Proposition 2.2. Appendix D, Proposition D.1 treats a linear spherical objective within its stated small-step regime. Boumal–Absil–Cartis, arXiv:1605.08101v2, Theorem 5 proves approximate stationarity under the fixed-step retraction assumptions there. The exact scalar dynamics and basin classification here follow independently from the frozen step and the displayed real-variable argument."))),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightRetraction"))]));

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
