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
            Node("radius-zero", "Radius zero at the south pole", "radius_eq_zero_iff", DescribeRole.Theorem,
                "For unit p and x, the radius is zero exactly when x = −p."),
            Node("radius-below-pi", "Radius below π away from the north pole", "radius_lt_pi_iff", DescribeRole.Theorem,
                "For unit p and x, the radius is strictly below π exactly when x differs from p."),
            Node("step-meridian", "Exact signed meridian update", "step_meridian", DescribeRole.Theorem,
                "For orthogonal unit p and u and all real η and r, the frozen normalized step sends the meridian point at r to the meridian point at r − A(r). The frozen norm formula gives the normalization factor √(1 + (η sin r)²), and the sine and cosine subtraction formulas give both coefficients. The angular recursion appears for scale-invariant losses in Graldi–Orvieto–Koloskova, arXiv:2611.29579v1, Proposition 2.2. Appendix D, Proposition D.1 analyzes that recursion for a linear spherical objective under its small-step hypotheses."),
            Node("radius-step", "One-step angular recurrence", "radius_step", DescribeRole.Theorem,
                "For unit p and x and any η ≥ 0, applying the normalized step sends the radius r to G(r)."),
            Node("radial-drop", "Strict radial descent through step size two", "radialStep_lt_self", DescribeRole.Theorem,
                "For 0 < η ≤ 2 and 0 < r < π, the turn is positive and strictly less than 2r by the sine and arctangent bounds. Hence G(r) < r."),
            Node("reversal-bounds", "Bounds on the reversal radius", "reversalRadius_bounds", DescribeRole.Theorem,
                "When η > 1, the reversal radius r₀ is strictly between zero and π/2."),
            Node("turn-at-reversal", "Turn at the reversal endpoint", "turning_at_reversal", DescribeRole.Theorem,
                "When η > 1, A(r₀) = r₀, so a step at the reversal radius has zero signed remainder."),
            Node("radial-step-inner", "Radial update on the reversing interval", "radialStep_inner", DescribeRole.Theorem,
                "When η > 1 and 0 < r < r₀, the next radius is A(r) − r and lies in (0,r₀)."),
            Node("south-convergence", "Norm convergence to the south pole", "tendsto_south", DescribeRole.Theorem,
                "For 0 < η ≤ 2, every unit start other than the north pole converges to −p in the ambient norm. The distance of a unit iterate to −p equals √(2 − 2 cos r), which tends to zero."),
            Node("outer-step", "Outer branch", "outerStep", DescribeRole.Definition,
                "The outer branch is H(r) = r − A(r)."),
            Node("outer-step-radial", "Radial update on the outer interval", "outerStep_eq_radial", DescribeRole.Theorem,
                "When η > 1 and r lies in [r₀,π], the next radius equals H(r)."),
            Node("outer-bijection", "Increasing bijection on the outer interval", "outerStep_bijective", DescribeRole.Theorem,
                "For η > 1, H is strictly increasing on [r₀,π] and maps that interval bijectively onto [0,π]. Its derivative is 1 − η cos r/(1 + (η sin r)²), positive on the interior because cos r < 1/η. Continuity and the endpoint values give surjectivity."),
            Node("arrival-radius", "Inverse-branch arrival latitudes", "arrivalRadius", DescribeRole.Definition,
                "Set b₀ = 0 and recursively take bₖ₊₁ to be the inverse image of bₖ under H on [r₀,π]. Mathlib's invFunOn specifies this inverse on the image."),
            Node("arrival-increases", "Exceptional latitudes increase to the north pole", "arrivalRadius_increases", DescribeRole.Theorem,
                "For η > 1 the sequence b is strictly increasing and tends to π. Its terms are below π, and the positive turn on the outer interval gives bₖ < bₖ₊₁. Continuity makes its limit a fixed point of H. The limit is positive, so the only possible limit is π."),
            Node("first-inner-entry", "Exact entry time and forward invariance", "first_inner_entry", DescribeRole.Theorem,
                "For η > 1, starting in (bₖ,bₖ₊₁) gives radius strictly above r₀ at every time n < k and radius in (0,r₀) at every time k+n. This follows by mapping each outer band to its predecessor and then applying inner invariance."),
            Node("first-south", "Exact first arrival at the actual south pole", "first_south_iff", DescribeRole.Theorem,
                "For unit p and x with x distinct from p and η > 1, the first iterate equal to −p has index k exactly when the initial radius is bₖ. The radius is zero exactly at −p and the scalar recurrence holds along the full vector orbit."),
            Node("critical-radius", "Radius of the critical latitude", "criticalRadius", DescribeRole.Definition,
                "The critical radius is q = arccos(−criticalHeight η)."),
            Node("critical-radius-data", "Turning angle at the critical latitude", "criticalRadius_data", DescribeRole.Theorem,
                "For orthogonal unit vectors p and u and η > 2, the critical two-cycle gives 0 < q and 2q < r₀, with A(q) = 2q. Both cycle points have radius q, so the radial update fixes q. The positive turn places q in the reversing interval, where the fixed radius gives A(q) = 2q."),
            Node("supercritical-basin", "Complete supercritical basin classification", "supercritical_basin", DescribeRole.Theorem,
                "For η > 2 and unit p,x with x distinct from p, either the initial radius is bₖ and first arrival at −p is exactly k, or it lies in (bₖ,bₖ₊₁). In the latter case the theorem constructs the initial orthogonal unit direction, certifies first entry at k and subsequent confinement, establishes radial convergence to q and gives the two parity limits with transverse sign (−1)ᵏ. The two polar starts are covered by the frozen fixed-point theorem."),
            Paragraph(Text("Boumal–Absil–Cartis, arXiv:1605.08101v2, Theorem 5 proves approximate stationarity under the fixed-step retraction assumptions there. The exact scalar dynamics and basin classification here follow independently from the frozen step and the displayed real-variable argument."))),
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
