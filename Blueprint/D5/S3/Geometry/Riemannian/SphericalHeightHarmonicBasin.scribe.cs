using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Riemannian;

internal sealed class SphericalHeightHarmonicBasinDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "South-pole convergence and exceptional latitudes for harmonic spherical height steps.",
        H("Basin and first arrival for harmonic spherical height descent"),
        Blocks(
            Node("time", "Offset time", "time", DescribeRole.Definition,
                "The offset time at index n is Tₙ = n + N."),
            Node("step-size", "Harmonic step size", "stepSize", DescribeRole.Definition,
                "The step size at time n is ηₙ = 2 − c/Tₙ. For 0 ≤ c < N these step sizes lie in (1, 2], are nondecreasing, and tend to 2."),
            Node("orbit", "Scheduled normalized orbit", "orbit", DescribeRole.Definition,
                "Start at x and apply the normalized spherical height step at ηₙ to obtain the iterate at index n + 1."),
            Node("time-positive", "Positive offset time", "time_pos", DescribeRole.Theorem,
                "For 0 ≤ c < N, every offset time Tₙ is positive."),
            Node("time-limit", "Divergence of the offset time", "time_tendsto", DescribeRole.Theorem,
                "For every real offset N, Tₙ tends to positive infinity."),
            Node("step-size-range", "Step size bounds", "stepSize_mem", DescribeRole.Theorem,
                "For 0 ≤ c < N, each step size belongs to (1,2]."),
            Node("step-size-limit", "Limit of the step schedule", "stepSize_tendsto", DescribeRole.Theorem,
                "For all real c and N, the step size tends to two."),
            Node("unit-orbit", "Unit norm along the scheduled orbit", "unit_orbit", DescribeRole.Theorem,
                "A unit initial point has unit norm at every iterate for any height axis and real schedule parameters."),
            Node("radius-recurrence", "Angular recurrence along the scheduled orbit", "radius_orbit_succ", DescribeRole.Theorem,
                "For unit p and x and 0 ≤ c < N, the next radius is the fixed-step radial update at the current ηₙ."),
            Node("squared-error", "Squared chordal error in terms of radius", "error_sq", DescribeRole.Theorem,
                "For unit p and x at angular radius r, the squared norm of x + p is 2 − 2 cos r."),
            Node("south-basin", "Convergence and persistence at the south pole", "south_basin", DescribeRole.Theorem,
                "For unit p and x and 0 ≤ c < N, the orbit converges in norm to −p if and only if x ≠ p. At x = p, the fixed-step pole law gives the constant orbit at p, and uniqueness of limits excludes convergence to the distinct pole −p. For x ≠ p, the angular radius lies below π and decreases whenever it is positive. Joint continuity of the radial update in step size and radius forces the limiting radius to be fixed at step size two, so strict descent at interior radii gives limit zero. For every unit start under the same assumptions, a hit xₖ = −p at any index k implies xₖ₊ₘ = −p for every natural m."),
            Node("inner-step-bound", "Contraction in the reversing interval", "inner_step_bound", DescribeRole.Theorem,
                "For 0 ≤ c < N and positive r below the reversal radius at index n, the next radius is positive and strictly less than (ηₙ − 1)r."),
            Node("inner-orbit", "Forward invariance of the scheduled reversing intervals", "inner_orbit", DescribeRole.Theorem,
                "For unit p and x and 0 ≤ c < N, an orbit inside the open reversing interval at index m stays inside each corresponding open interval at every index m + n."),
            Node("landing-step", "One-step landing latitude", "landing_iff_reversal", DescribeRole.Theorem,
                "Let p and x be unit vectors and let 0 ≤ c < N. At any natural index n with scheduled iterate xₙ ≠ −p, the next iterate satisfies xₙ₊₁ = −p if and only if the angular radius of xₙ equals arccos(1/ηₙ), where ηₙ = 2 − c/(n + N). A radius in the open reversing interval stays positive after the step. The radial update on the outer interval [arccos(1/ηₙ), π] is strictly increasing and vanishes at its left endpoint."),
            Node("landing-radius", "Backward outer composition", "landingRadius", DescribeRole.Definition,
                "A landing with zero steps remaining has radius zero. With k + 1 steps remaining, take the outer inverse at the current step size of the landing radius for k steps remaining at the next time."),
            Node("first-south", "Exact first arrival", "first_south_iff", DescribeRole.Theorem,
                "Let p and x be unit vectors and let 0 ≤ c < N. For any natural index k, the scheduled orbit satisfies xₖ = −p and xⱼ ≠ −p for every natural j < k if and only if the initial radius equals landingRadius(c, N, k, 0). For k = 0 the landing radius is zero and there are no earlier indices. The reversal radii arccos(1/ηₙ) are nondecreasing in n. When c = 0, each ηₙ is 2 and each reversal radius is π/3. An orbit entering an open reversing interval stays at positive radius, so each iterate before a first hit lies in its time-indexed outer interval [arccos(1/ηₙ), π], where the inverse is unique. Conversely, the backward composition gives a positive radius in the outer interval at every earlier index and radius zero at index k.")),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightBasin")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/Riemannian/SphericalHeightRetraction"))]));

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
