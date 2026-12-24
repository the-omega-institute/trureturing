using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Comparability;

internal sealed class RoundedCutsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Comparability/RoundedCuts.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rounded cut paths certify chain coverage, and monotone endpoint scans compute their allowed transition windows.",
        H("Rounded paths on a comparability chain"),
        Blocks(
            Paragraph(Text("A cut of a chain indexed from 0 to c is a state x from 0 to 2c. Its lower endpoint is floor(x/2) and its upper endpoint is floor((x+1)/2). With an interval count μ and common height h, the edge from (a,b) to (d,e) requires b≤d and μ(b,d)≤h≤μ(a,e).")),
            Theorem("coverage", "recoverLongChain_sound", "Coverage by endpoints and strict inner intervals",
                "When the ranking contains every vertex of an increasing chain, a successful direct recovery returns an admissible height, an accepted path, and its exact assembled list. Each chain index is either a cut endpoint or in a successive strict inner interval. The padded list starts with the entire filtered inner list, so membership in that list gives coverage directly."),
            Theorem("padding", "transition_has_fixed_padded", "Fixed padding for an accepted transition",
                "For a duplicate-free ranking and an increasing chain in a transitive Boolean relation, an accepted transition at h below the ranking length selects exactly the fixed list for its four endpoints and height. The list has no duplicates and has length h. It contains every ranked vertex in the inner interval and lies in the outer interval."),
            Theorem("windows", "contains_iff_transition", "Forward scan computes the transition windows",
                "When μ is nondecreasing under interval inclusion, the computed half-open window for each cut contains exactly the destinations that satisfy the transition inequalities. The left endpoint is the first successful lower test and the exclusive right endpoint is the first upper failure after the ordering condition. Both endpoints are monotone in the source cut."))));

    private static DocumentBlock Theorem(string id, string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
