using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Metric;

internal sealed class SmarandacheVariableAnchorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Metric/SmarandacheVariableAnchor";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/smarandache2010ninegeometry");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict variable-anchor secant-ratio locus of transverse ellipsoids.",
        H("Ratio points on common secant lines"),
        Blocks(
            Paragraph(Text("Smarandache’s Problem 9.3 replaces the spheres in the ratio-division "
                + "construction by ellipsoids. The common anchor varies and every line through it "
                + "is eligible if the two second points exist and are distinct. "
                + "https://arxiv.org/pdf/1003.2153v4#page=11")),
            Theorem("attainsAt_iff", "Membership at a fixed common anchor",
                "Write d = X − A for a target distinct from A. The equation on A + td is "
                + "t(tQ(d) + Df(A)[d]) = 0. Each true second point has the unique nonzero root "
                + "of this equation. A ratio point at X is attained precisely when the two roots "
                + "are nonzero and distinct and their weighted sum is 1 + k. Multiplying the "
                + "weighted equality by Q₁(d)Q₂(d) gives the quartic residual. This extends "
                + "the pinned planar radial test for Problem 9.1. "
                + "https://github.com/Okidoki9903/unsolved-science/blob/b268ea8baa86d7f66a303208ee5396058ace6b5d/submissions/solutions/ARXM-30156/artifacts/noeloo6-ellipse-division-locus/README.md#L3-L53"),
            Theorem("exists_attainsAt_tangentFactor_ne_zero", "A strict secant with nonzero tangent factor",
                "The difference of the alternating factor at u + h and u − h is "
                + "2(Q₁(h)Q₂(u) − Q₂(h)Q₁(u)). If the factor vanishes for every u, positive "
                + "definiteness and h ≠ 0 imply proportionality. The two normal values, their "
                + "cross-multiplied difference, the weighted numerator and the tangent factor "
                + "have witnesses of nonvanishing. Their product also has a witness, since "
                + "each restricts to a polynomial on every affine line over the reals."),
            Theorem("hasStrictDerivAt_residual", "Derivative along a moving common anchor",
                "At a residual zero, differentiation at fixed X along a common tangent gives "
                + "the product of the cross-multiplied root difference and the tangent factor, "
                + "scaled by −2k/((1 + k)Q₁(d)Q₂(d))."),
            Theorem("interior_nonempty_euclidean", "Interior for nonproportional ellipsoids",
                "Independent normals give a regular local arc of common zeros with a nonzero "
                + "tangent. At a strict ratio point with nonzero tangent factor, the residual "
                + "has a nonzero derivative along this arc. The implicit function theorem "
                + "chooses an anchor on the arc for every nearby target. Continuity preserves "
                + "the three distinctness inequalities, so each target is attained."),
            Theorem("proportional_locus_contained_in_ellipsoid", "Proportional quadratic parts",
                "After normalizing to a common quadratic part, the ratio points satisfy the "
                + "weighted average of the two equations. Completing the square gives a common "
                + "ellipsoid, and transversality ensures its radius is positive."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
