using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.HollomSwap;

internal sealed class HollomSwapCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Core.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Perfect matchings and strict two-edge swaps", H("Perfect matchings and strict two-edge swaps"),
        Blocks(
            Paragraph(Text("In a complete graph the vertices in two distinct matching edges are distinct. Both alternate pairings are represented by the two orders of the endpoints of the second edge. The target n stays fixed when scoring a swap.")),
            Node("perfect", "Perfect", "Perfect",
                "A finite set of unordered edges is perfect if every edge has distinct endpoints and every vertex belongs to exactly one of its edges.", DescribeRole.Definition),
            Node("edges", "Edges", "edges",
                "The number of edges of the specified colour in the given finite edge set.", DescribeRole.Definition),
            Node("dev", "Dev", "dev",
                "The integer number of edges of a given colour in the finite set, minus the target n.", DescribeRole.Definition),
            Node("score", "Score", "score",
                "The sum over the entire finite palette of absolute integer deviations from n. This is the unscaled score in Hollom equation (1.2) and journal equation (2).", DescribeRole.Definition),
            Node("swap", "Swap", "swap",
                "Erase the unordered edges ab and xy, then insert ax and by.", DescribeRole.Definition),
            Node("strict", "Strict", "Strict",
                "For every ordered choice a, b, x, y representing two distinct matched edges ab and xy, the swap inserting ax and by strictly increases the score. Choosing y, x for the last two entries tests the other pairing.", DescribeRole.Definition),
            Node("unique-edge", "Unique edge", "unique_edge",
                "Two edges of a perfect matching incident to the same vertex coincide.", DescribeRole.Theorem),
            Node("score-eq-twice", "Score eq twice", "score_eq_twice",
                "If the edge set has n times the number of colours many edges, the score equals twice the sum over colours of the positive parts of the deviations.", DescribeRole.Theorem),
            Node("perfect-card", "Perfect card", "perfect_card",
                "On any finite vertex type, twice the size of a perfect matching is the number of vertices.", DescribeRole.Theorem),
            Node("swap-perfect", "Swap perfect", "swap_perfect",
                "For two distinct edges of a perfect matching, the swap produces a perfect matching on the same vertices.", DescribeRole.Theorem),
            Node("dev-swap", "Dev swap", "dev_swap",
                "Under the same hypotheses, the new deviation at any colour equals the old deviation minus the two indicators of that colour on the erased edges plus the two indicators on the inserted edges.", DescribeRole.Theorem),
            Node("sum-dev", "Sum dev", "sum_dev",
                "If the edge set has n times the number of colours many edges, the deviations over all colours sum to zero.", DescribeRole.Theorem),
            Node("score-two-profile", "Score two profile", "score_two_profile",
                "Under the matching-size equality, score two gives distinct colours s and d, and the deviation at every colour i is the indicator of i equal to s minus the indicator of i equal to d.", DescribeRole.Theorem),
            Node("cross-no-deficit-of-surplus", "Cross no deficit of surplus", "cross_no_deficit_of_surplus",
                "In a finite host with a strict perfect matching of score two, the matching-size equality and the displayed surplus and deficit profile, take distinct matched edges ab and xy with ab of surplus colour. The colour of ax differs from the deficit colour.", DescribeRole.Theorem),
            Node("cross-not-both-deficit-of-deficit", "Cross not both deficit of deficit", "cross_not_both_deficit_of_deficit",
                "In a finite host with a strict perfect matching of score two, the matching-size equality and the displayed surplus and deficit profile, take distinct matched edges ab and xy with ab of deficit colour. At least one of ax and by has colour different from the deficit colour.", DescribeRole.Theorem),
            Node("host", "Host", "host",
                "The finite set of all unordered pairs of distinct vertices of the complete graph.", DescribeRole.Definition),
            Node("balanced", "Balanced", "Balanced",
                "For every palette element the number of host edges of that colour equals n times the number of vertices minus one, with the subtraction performed before multiplication.", DescribeRole.Definition),
            Node("score-nonneg", "Score nonneg", "score_nonneg",
                "The score of every finite edge set at every target is nonnegative.", DescribeRole.Theorem),
            Node("unrestricted-upper", "Unrestricted upper", "unrestricted_upper",
                "For positive n and a finite host with twice n times the palette size many vertices, every strict perfect matching has score at most zero if the palette size is at most two and at most two otherwise. There is no host balance hypothesis.", DescribeRole.Theorem),
            Node("gap-upper", "Gap upper", "gap_upper",
                "For the same strict perfect matching M and for any finite edge set N, the score of M minus the score of N under the same colouring and target is at most two.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        string prose, DescribeRole role) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
