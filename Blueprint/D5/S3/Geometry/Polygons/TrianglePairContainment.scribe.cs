using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Polygons;

internal sealed class TrianglePairContainmentDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/bose2026containment");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Direct similarities of a fixed triangle isolate every pair in one general-position sample.",
        H("Exact pair intersections with rotated triangles"),
        Blocks(Describe.Lean(
            DescribeId.Create("triangle-pair-containment"),
            DeclarationHandle.Create("D5/S3/Geometry/Polygons/TrianglePairContainment.exists_generalPosition_exact_pair_intersections"),
            H("One sample realizes every pair"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Fix noncollinear vertices x, y, z in the complex plane and let T be "
                    + "their filled convex hull. For every integer n ≥ 2 there is one n-point sample "
                    + "given by an injective map p from Fin n into the complex plane. No three sample points are "
                    + "collinear. For any distinct indices i and j, the secant vector p(j) − p(i) differs "
                    + "from every real multiple of each original edge vector y − x, z − y, and x − z. "
                    + "For each such pair, one can choose a planar rotation, a positive uniform scale, "
                    + "and a translation so that the transformed T intersects the range of p in exactly "
                    + "{p(i), p(j)}.")),
                Paragraph(Text("Orient a longest side from u to v and send u to 0 and v to 1 by a direct "
                    + "similarity, with the apex at (a, b) where 0 < a < 1 and b > 0. Take p(i) = (i, εi²) "
                    + "on a shallow parabola. For all pairs use one ε > 0 with 2(n + 1)bε < a and with "
                    + "2(n + 1)ε smaller than every positive finite slope of an original edge. Each secant "
                    + "has finite positive slope ε(i + j) below 2(n + 1)ε, so it is parallel to none of "
                    + "the original edges. Successive secants through three ordered indices have "
                    + "distinct slopes.")),
                Paragraph(Text("For i < j, set c = (p(j) − p(i))/(v − u). Use the positive scale |c|, "
                    + "rotation given by multiplication by c/|c|, and translation p(i) − cu. The base "
                    + "endpoints become p(i) and p(j), and the apex has relative horizontal position "
                    + "a − bε(i + j) strictly between 0 and 1. The filled copy lies "
                    + "in the vertical strip between the pair and on or above their secant. Points with "
                    + "indices outside the pair's interval lie outside the strip, and points with "
                    + "intermediate indices lie strictly below the secant.")),
                Paragraph(Text("In §8 (printed p. 21), the authors explicitly ask as future work what "
                    + "happens when the convex shape may rotate by any angle. For the triangle case, "
                    + "the exact intersections show that the universal guarantee of additional sample "
                    + "points is zero."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("bose-2026-triangle-containment-arbitrary-rotation"), ResolutionKind.Proved)))));
}
