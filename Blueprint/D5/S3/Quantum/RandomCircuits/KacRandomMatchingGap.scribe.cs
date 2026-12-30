using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.RandomCircuits;

internal sealed class KacRandomMatchingGapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/RandomCircuits/KacRandomMatchingGap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Under conditional Alon-Puder Loewner bounds on commuting orthogonal projections, random-matching averaging satisfies the Loewner bound N_S <= (3/4 - 1 / (d (d - 1)^2)) (1 - P_S) + P_S for every positive even size d = |S|.",
        H("Conditional Loewner-order bound for random-matching averaging and block clipping"),
        Blocks(
            Paragraph(Text("For any finite-dimensional complex matrix algebra and any finite ground set S equipped with orthogonal projections P_B (B subseteq S) commuting on disjoint subsets, the random-matching averaging operator N_S equals 1 when |S| < 2 and satisfies the recursion N_S = (1 / C(|S|, 2)) sum_{|e| = 2} P_e N_{S \\ e} whenever |S| >= 2.")),
            Paragraph(Text("Assuming the Alon-Puder k-subset Loewner bounds with g_k(d) = (d + 1) k (k - 1) / ((k + 1) d (d - 1)) at k = 2 and k = |T| - 2 for every finite even set T with |T| >= 4, a Loewner-order induction establishes N_S <= (3/4 - 1 / (d (d - 1)^2)) (1 - P_S) + P_S for every even d = |S| >= 2.")),
            DefNode("alonPuderGap", "Alon-Puder hypergraph spectral gap function",
                "For natural numbers k and n, alonPuderGap k n equals (n + 1) k (k - 1) / ((k + 1) n (n - 1)), evaluating to 0 at n = 0 or n = 1 by real division by zero."),
            DefNode("subsetAvg", "Uniform k-subset projection average",
                "For a projection family P indexed by finite subsets of a ground type, subsetAvg P k S is the uniform average of P B over all k-element subsets B of S (and equals 0 when k > |S|)."),
            DefNode("matchingAvg", "Random-matching averaging operator",
                "Defined recursively by matchingAvg P S = 1 when |S| < 2, and the uniform average of P e * matchingAvg P (S \\ e) over all 2-element subsets e of S when |S| >= 2."),
            ThmNode("alonPuder_matching_gap_identity", "Exact rational induction identity for the matching gap",
                "For every integer d >= 2, (3/4) alonPuderGap 2 d + (1/4) alonPuderGap (d - 2) d = 1/4 + 1 / (d (d - 1)^2)."),
            ThmNode("random_matching_uniform_spectral_gap", "Conditional Loewner-order bound for random-matching averaging",
                "Whenever orthogonal projections P_B commute on disjoint subsets and satisfy the Alon-Puder Loewner bound at k = 2 and k = |T| - 2 on all finite even sets T with |T| >= 4, matchingAvg P S is bounded in the Loewner order by (3/4 - 1 / (|S| (|S| - 1)^2)) (1 - P_S) + P_S for every even S with |S| >= 2."),
            DefNode("clipWeight", "Subnormalized block clipping weight",
                "For real block trace p and threshold cap, clipWeight p cap equals 1 when p <= 0 and min(1, cap / p) when p > 0."),
            DefNode("clippedBlock", "Subnormalized clipped matrix block",
                "Scales a square complex matrix sigma by clipWeight (Re Tr sigma) cap; for positive semidefinite sigma and cap >= 0, this preserves positivity and caps the real trace at cap."),
            ThmNode("fiber_excess_le_marginal_excess", "Fiber excess transfer from marginal weights",
                "For any nonnegative joint weights r on A x W, any threshold c >= 0, and any map f : A x W -> Gamma whose restriction to each second-coordinate slice w is injective (equivalently, each fiber injects into W via the second coordinate), the total excess above |W| c summed over fibers is at most the marginal excess above c summed over A."),
            ThmNode("subnormalized_block_clipping", "Subnormalized occupation-block clipping and Hilbert-Schmidt bound",
                "For any threshold cap >= 0, clipping every positive semidefinite block of a unit-trace block-diagonal matrix to trace at most cap preserves positivity and operator domination, removes exact trace mass sum_a max(Re Tr(sigma_a) - cap, 0), and bounds the sum of squared Hilbert-Schmidt norms sum_a Re Tr(tau_a^2) by cap."))));

    private static DocumentBlock DefNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("kac-matching-gap-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static DocumentBlock ThmNode(string name, string title, string prose) => Describe.Lean(
        DescribeId.Create("kac-matching-gap-" + name.Replace('_', '-').ToLowerInvariant()),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
        AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
