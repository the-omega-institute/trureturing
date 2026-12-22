using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Metric;

internal sealed class SmarandacheVariableAnchorDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Metric/SmarandacheVariableAnchor";
    private static readonly LibraryNoteRef Smarandache =
        LibraryNoteRef.Create("D5/L/Convexity/smarandache2010ninegeometry");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict variable-anchor secant-ratio locus of transverse ellipsoids.",
        H("Ratio points on common secant lines"),
        Blocks(
            Paragraph(Text("Smarandache’s Problems 9.2 and 9.3 motivate this variable-anchor "
                + "ellipsoid locus. For k > 0, use X = (B₁ + kB₂)/(1 + k), where A is a common "
                + "anchor and A, B₁, B₂ are pairwise distinct points on one line. Each Bᵢ lies "
                + "on its corresponding ellipsoid. All such lines are allowed, including lines "
                + "that meet the line of centers. The conclusions concern interior and containment. "
                + "https://arxiv.org/pdf/1003.2153v4#page=11")),
            Result("fixed-anchor-membership", "attainsAt_iff", "Membership at a fixed common anchor",
                DescribeRole.Lemma,
                "At a common zero A, write d = X − A for a target distinct from A. The ith "
                + "equation on A + td is t(tQᵢ(d) + Nᵢ(d)) = 0, with Nᵢ = Dfᵢ(A). The "
                + "quadratic parts are positive definite. The target is attained through A "
                + "exactly when the parameters tᵢ = −Nᵢ(d)/Qᵢ(d) are nonzero and distinct and "
                + "t₁ + kt₂ = 1 + k. Clearing denominators gives the quartic residual "
                + "(1 + k)Q₁(d)Q₂(d) + N₁(d)Q₂(d) + kN₂(d)Q₁(d). This extends the "
                + "away-from-anchor planar radial test by NOELOO6 for Problem 9.1. "
                + "https://github.com/Okidoki9903/unsolved-science/blob/b268ea8baa86d7f66a303208ee5396058ace6b5d/submissions/solutions/ARXM-30156/artifacts/noeloo6-ellipse-division-locus/README.md#L3-L53"),
            Result("strict-secant", "exists_attainsAt_tangentFactor_ne_zero",
                "A strict secant with nonzero tangent factor",
                DescribeRole.Lemma,
                "The difference of the alternating factor at u + h and u − h is "
                + "2(Q₁(h)Q₂(u) − Q₂(h)Q₁(u)). If the factor vanishes for every u, positive "
                + "definiteness and h ≠ 0 imply proportionality. For nonproportional parts and "
                + "a surjective pair of normals, the two normal values, their cross-multiplied "
                + "difference, the weighted numerator and the tangent factor each have a "
                + "nonvanishing witness. All five are nonzero in some common direction since "
                + "they restrict to polynomials on every real affine line. The resulting ratio "
                + "point differs from A and retains the nonzero factor in its displacement."),
            Result("anchor-derivative", "hasStrictDerivAt_residual", "Derivative along a moving anchor",
                DescribeRole.Lemma,
                "Fix X, write d = X − A(0), assume the arc A is strictly differentiable at zero "
                + "with derivative h, and write Nᵢ = Dfᵢ(A(0)) and Qᵢ(d) = Bᵢ(d,d) with Bᵢ "
                + "symmetric bilinear. If N₁(h) = N₂(h) = 0, "
                + "Q₁(d)Q₂(d) ≠ 0 and the residual vanishes at t = 0, its strict derivative "
                + "for the moving displacement X − A(t) is "
                + "−2k (N₂(d)Q₁(d) − N₁(d)Q₂(d)) (B₁(h,d)Q₂(d) − B₂(h,d)Q₁(d)) "
                + "/ ((1 + k)Q₁(d)Q₂(d))."),
            Result("nonproportional-interior", "interior_nonempty_euclidean",
                "Interior for nonproportional ellipsoids",
                DescribeRole.Theorem,
                "In Euclidean three-space, take two positive-definite nonproportional quadratic "
                + "parts and a common zero with linearly independent normals. For every k > 0 "
                + "the strict variable-anchor ratio locus has nonempty interior. The independent "
                + "normals give a regular local arc of common zeros. The residual has a nonzero "
                + "derivative along this arc at a strict ratio point with nonzero tangent factor. "
                + "The implicit function theorem chooses an anchor on the arc for every nearby "
                + "target. Continuity preserves the three distinctness inequalities, so each "
                + "target is attained. A fixed sphere–ellipsoid pair and anchor already give "
                + "a midpoint locus that no nonzero polynomial of degree at most two contains. "
                + "https://github.com/the-omega-institute/trureturing/pull/46444", Smarandache),
            Result("proportional-containment", "proportional_locus_contained_in_ellipsoid",
                "Proportional quadratic parts",
                DescribeRole.Theorem,
                "If Q₁ is positive definite and Q₂ = cQ₁ for c > 0, there are a center o and "
                + "r > 0 such that Q₁(X − o) = r throughout the strict locus. "
                + "Here r is the squared radius in the quadratic "
                + "norm, given by Q₁(A − o) for the transverse common zero A. Every ratio point "
                + "satisfies (f₁(X) + (k/c)f₂(X))/(1 + k) = 0. Completing the square gives the "
                + "center, and linear independence of the normals at A makes r positive. "
                + "The FORM-20339 homothetic calculation uses second parameters that can be "
                + "zero or equal. "
                + "https://github.com/Okidoki9903/unsolved-science/blob/53c7e5917839fecb6acd553e04f425a11af8b086/submissions/solutions/FORM-20339/artifacts/noeloo6-elementary-geometry-open-problems/ElementaryGeometryOpenProblems.lean#L1004-L1069",
                Smarandache))));

    private static DocumentBlock Result(string id, string name, string title, DescribeRole role,
        string prose, params LibraryNoteRef[] acknowledgements) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(acknowledgements),
            Blocks(Paragraph(Text(prose))), role);
}
