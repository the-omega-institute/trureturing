using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum;

internal sealed class QPECircularTailMaximumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Maxima of the inclusive circular QPE tail", H("Maxima of the inclusive circular QPE tail"), Blocks(
            Paragraph(Text("Write Q = 2M = 2^(n + 1), a for the folded offset, r = Qε for the radius in grid units, and F_N(a) for the tail obtained by discarding the first N ranks. For 0 < r ≤ 1/2 the maximum is one, attained exactly at offsets a ≥ r. Nonpositive radii give one at every phase. Every offset in [0, 1/2] is realized by the phase a/Q.")),
            Result("midpoint-maximum", "circularTail_midpoint_maximum", "Midpoint maximum",
                "Let 1/2 < r = m + s < M with integer m and 0 ≤ s ≤ 1/2. At positive offset the strict good count is 2m + 1 for a < s and 2m otherwise. The count at the midpoint is 2m, so the maximum is F_(2m)(1/2), attained precisely at the midpoint. The center has zero tail."),
            Result("boundary-or-midpoint", "circularTail_boundary_or_midpoint_maximum", "Boundary and midpoint candidates",
                "Let r = m + s with integer 0 ≤ m < M and 1/2 < s < 1. The strict good count is 2m + 1 at 0 < a ≤ 1 − s and 2m + 2 at a > 1 − s. The equality a = 1 − s retains the rank at the radius in the inclusive tail. The maximum is the larger of F_(2m+1)(1 − s) and F_(2m+2)(1/2). Each candidate offset maximizes exactly when its value is at least the other value. If the latter tail is empty, the boundary alone maximizes."),
            Result("unique-switch", "evenGridFixedTail_unique_radius_switch", "Unique switch between candidates",
                "When 2m + 2 < Q, the midpoint candidate is positive and strictly below F_(2m+1)(1/2), since the omitted midpoint rank has positive mass. Continuity and strict increase of F_(2m+1) from zero at the center give a unique offset b in (0, 1/2) where the candidates agree. The boundary wins for 1 − s > b and the midpoint wins for 1 − s < b. Both offsets maximize at equality."),
            Paragraph(Text("For Q = 1, put a = foldedOffset 1 θ. The sole label has probability one and circular distance a. At every real radius ε the tail equals one if ε ≤ a and zero otherwise. Every a in [0, 1/2] is realized. For ε ≤ 0 every phase maximizes with value one. For 0 < ε ≤ 1/2 the maximizing folded offsets are exactly a ≥ ε, with value one. For ε > 1/2 every phase maximizes with value zero.")),
            Result("large-radius", "circularTail_large_radius", "Antipodal and larger radii on all grids",
                "For Q = 2^n and ε ≥ 1/2 the tail equals one precisely when n = 0, ε = 1/2 and foldedOffset 1 θ = 1/2. It equals zero in every other case. For positive even grids the only possible retained label at equality lies at the antipode of a grid-center phase and has zero probability. At the singleton equality radius only the antipodal phase maximizes. For ε > 1/2 on any grid, or ε ≥ 1/2 on a positive even grid, every phase maximizes with value zero.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Quantum/QPEFixedTailMonotonicity")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Quantum/QPECircularTailThreshold")),
        ]));

    private static DocumentBlock Result(string id, string name, string title, string detail) =>
        Describe.Lean(DescribeId.Create(id),
            DeclarationHandle.Create("D5/S3/Quantum/QPECircularTailMaximum." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(detail))), DescribeRole.Theorem);
}
