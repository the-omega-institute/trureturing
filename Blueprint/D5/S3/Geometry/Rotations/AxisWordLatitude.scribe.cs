using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Rotations;

internal sealed class AxisWordLatitudeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Rotations/AxisWordLatitude.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact state reachability for a chronological list of full axis circles.",
        H("Latitude bands for prescribed rotation words"),
        Blocks(
            Node("reachability", "Reachable", "Chronological reachability",
                "A word with no axes reaches exactly its input. For a first axis and a remaining list, "
                + "apply an actual orthogonal isometric equivalence of determinant one fixing the first "
                + "axis, then apply the remaining list to the result. Identity is available at every slot."),
            Node("links", "links", "Angular links",
                "The lists of axes and links have the same length. The first link is the angle from the "
                + "input to the first axis. Each subsequent link is the angle between consecutive axes. "
                + "On the unit sphere the angle is arccosine of the inner product."),
            Node("advance", "advance", "Interval update",
                "Given current lower and upper endpoints L and U, and next angular link d, the new "
                + "lower endpoint is max(0, L − d, d − U). The new upper endpoint is "
                + "min(π, U + d, 2π − L − d)."),
            Node("latitude-band", "latitudeBand", "Interval recurrence",
                "Starting from (0, 0), process the links in order by the interval update. "
                + "After the first link the interval is the singleton at the initial colatitude."),
            Node("folded-band", "foldedBand", "Folded interval",
                "Replace each link s by b = min(s, π − s). Let S be the sum of these b values "
                + "and M their maximum, with maximum zero for the empty list. Put A = max(0, 2M − S) "
                + "and B = min(π, S). Use [A, B] when the number of links strictly above π/2 is even, "
                + "and [π − B, π − A] when it is odd."),
            Describe.Lean(DescribeId.Create("exact-band"), DeclarationHandle.Create(
                Prefix + "prescribed_axis_word"), H("Exact reachable colatitudes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry"),
                    LibraryNoteRef.Create("D5/L/LieTheory/hamada2014twoaxisrotations"),
                    LibraryNoteRef.Create("D5/L/Convexity/kapovichmillson1997sphericalpolygons")),
                Blocks(
                    Paragraph(Text("For a unit input and a chronological list of unit axes, the "
                        + "recurrence and folded formula give the same ordered endpoint pair. Measure "
                        + "colatitude from the final axis, or from the input for the empty word. A unit "
                        + "target is reachable exactly when its colatitude lies in the closed interval. "
                        + "The lower endpoint is at most the upper endpoint, and every latitude in the "
                        + "interval has a reachable unit representative. This includes both endpoints, "
                        + "polar targets, and repeated, parallel or antipodal consecutive axes.")),
                    Paragraph(Text("Equal-latitude transitivity of the full axis circle permits the "
                        + "last rotation once a point with the correct colatitude is reached. For "
                        + "consecutive axes at angle d, the preceding colatitude r and new colatitude t "
                        + "must satisfy the three triangle inequalities and d + r + t ≤ 2π. The "
                        + "triangle insertion construction from the rank-three cycle feasibility proof "
                        + "realizes them for the given pair of axes. Intersecting the allowed preceding "
                        + "latitudes with the previous band gives the interval update.")),
                    Paragraph(Text("For short links, the update adds the new link to the sum and "
                        + "takes the maximum with it. The upper endpoint clips at π and the lower "
                        + "endpoint is the positive part of the largest link minus the sum of the others. "
                        + "Supplementing a link reflects the band, and band reflection commutes with "
                        + "each update. Two reflections cancel.")),
                    Paragraph(Text("Two consecutive links of 30 degrees give the band from 0 to 60 "
                        + "degrees. Links of 10 and 50 degrees give the band from 40 to 60 degrees. "
                        + "Both lists can be realized on a great circle and have the same sum.")),
                    Paragraph(Text("The full rank-three cycle theorem characterizes closed spherical "
                        + "side lengths by odd-subset inequalities for cycles of at least three edges. "
                        + "Here the triangle construction is applied directly, with two specified "
                        + "axes and one point to place at each step. The two-axis generation theorem "
                        + "allows arbitrary finite words and concerns operator equality. Hamada "
                        + "determines the shortest two-axis operator factorization. The band here "
                        + "addresses state transfer with an already specified list of axes."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
