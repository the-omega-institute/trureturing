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
            Node("south-basin", "Convergence and persistence at the south pole", "south_basin", DescribeRole.Theorem,
                "For unit p and x with x distinct from p and 0 ≤ c < N, the orbit converges in norm to −p. Its angular radius decreases at every positive radius less than π. Joint continuity of the radial update in step size and radius forces the limiting radius to be fixed at step size two. Strict descent at every interior radius therefore gives limit zero. Every arrival at −p persists under the remaining steps."),
            Node("landing-step", "One-step landing latitude", "landing_iff_reversal", DescribeRole.Theorem,
                "A unit orbit at positive angular radius reaches −p on the next step precisely when its current radius equals arccos(1/ηₙ). The inner interval maps to positive radii, and the increasing outer branch has a unique zero."),
            Node("landing-radius", "Backward outer composition", "landingRadius", DescribeRole.Definition,
                "A landing with zero steps remaining has radius zero. With k + 1 steps remaining, take the outer inverse at the current step size of the landing radius for k steps remaining at the next time."),
            Node("first-south", "Exact first arrival", "first_south_iff", DescribeRole.Theorem,
                "For unit p and x, first arrival at index k is equivalent to the initial radius being the backward outer composition of length k. The reversing interval has increasing endpoints along the schedule, and a positive orbit that enters it stays positive inside the successive intervals. Every step before a finite first arrival thus belongs to the outer interval, where the inverse is unique.")),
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
