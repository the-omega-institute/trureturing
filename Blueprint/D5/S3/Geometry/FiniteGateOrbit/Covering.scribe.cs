using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGateOrbit;

internal sealed class CoveringDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FiniteGateOrbit/Covering";
    private static readonly LibraryNoteRef Chapter =
        LibraryNoteRef.Create("D5/L/Convexity/omegainstitute2026finitegatepolytope");
    private static readonly LibraryNoteRef MatsumotoAmano =
        LibraryNoteRef.Create("D5/L/LieTheory/matsumotoamano2008cliffordt");
    private static readonly LibraryNoteRef GilesSelinger =
        LibraryNoteRef.Create("D5/L/LieTheory/gilesselinger2019normalform");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact finite H,T state-orbit covering",
        H("Exact finite H,T state-orbit covering"),
        Blocks(
            Item("mem_orbit_iff", "Reachability by chronological words",
                "At any natural budget L, a point belongs to the recursively defined orbit exactly when a word of length at most L reaches it. Start at (0,0,1) and read the letters from left to right. The H action sends (x,y,z) to (z,−y,x), and T sends it to ((x−y)/√2,(x+y)/√2,z). Each literal letter costs one step. The empty word is allowed."),
            Item("first_arrivals", "Exact first arrivals and cumulative orbit",
                "For every budget L from zero through six, the frontier equals the corresponding first-arrival list as a set, and the orbit is the cumulative list through L. Apply H and T to the previous frontier, remove states already reached, and check all resulting coordinates using the square-root-two identity. Applying a letter to a state from a shorter prefix can only produce a state already in the orbit."),
            Item("orbit_count", "Distinct reachable states",
                "The reachable states at budgets zero through six number 1, 2, 3, 5, 8, 13 and 19, respectively. The first-arrival lists have disjoint entries, certified by the exact coordinate inequalities."),
            Item("coveringRadius_eq", "Angular covering radius",
                "At every budget, the supremum over unit directions of the nearest reachable-state angle equals arccosine of the signed minimum support height. The finite orbit attains each maximum dot product. Arccosine reverses the order, and the continuous support attains its minimum on the compact unit sphere."),
            Item("closedBall_subset_hull", "Centered closed balls",
                "For any budget and any nonnegative radius r, the centered closed Euclidean ball of radius r is contained in the orbit hull exactly when r is at most the signed minimum support height. Evaluating at r times a minimizing unit direction gives necessity. A separating functional for an exterior point, represented by its Euclidean normal, gives sufficiency."),
            Item("exact_margins", "Seven sharp signed support margins",
                "Write d = √2 and b = d−1. At budgets zero through six the margins are −1, −1/√2, −1/√(5−2d), −1/√(5+2d), 0, 1/√7 and 1/√(5−2d). The first four lower bounds follow from nonnegative combinations of active states, with equality along the opposite supporting vector. The two signed Y poles and the nonnegative z coordinates give zero at budget four. At budget five the polar constraints bound the squared norm by seven, attained by (b,1,−1−d). At budget six the poles and the equatorial octagon bound the squared norm by 5−2d, attained by (−1,b,−1)."),
            Item("wrapping_thresholds", "Least budgets for containing the center",
                "For every natural budget L, the origin belongs to the hull exactly when L is at least four, and belongs to its ambient interior exactly when L is at least five. A zero-radius closed ball detects containment and a positive-radius ball detects interior. Hull inclusion preserves both properties as the budget grows.")
        )));

    private static DocumentBlock Item(string name, string title, string explanation) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Chapter, MatsumotoAmano, GilesSelinger),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
