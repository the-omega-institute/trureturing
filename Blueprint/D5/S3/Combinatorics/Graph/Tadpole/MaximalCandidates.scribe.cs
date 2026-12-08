using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class MaximalCandidatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/MaximalCandidates.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict extensions of tadpole candidates are counted by finite arithmetic tests.",
        H("Counting Strict Candidate Extensions"),
        Blocks(
            Paragraph(Text(
                "The definitions in FiniteCandidates take a finset of indices and a map candidate "
                + "from indices to finsets of elements with decidable equality.")),
            Node("tadpole-maximal-candidates", "maximalCandidates", DescribeRole.Definition,
                "maximalCandidates filters the distinct members of indices.image(candidate) to those "
                + "with no strict superset in that image."),
            Node("tadpole-extension-count", "extensionCount", DescribeRole.Definition,
                "extensionCount at i sums one over each j in indices with candidate(i) ⊆ candidate(j) "
                + "and card(candidate(i)) < card(candidate(j)), and zero over the other indices."),
            Node("tadpole-candidate-orders", "candidateOrders", DescribeRole.Definition,
                "candidateOrders is the image of maximalCandidates under Finset.card."),
            Node("tadpole-candidate-orders-membership", "mem_candidateOrders_iff", DescribeRole.Theorem,
                "A natural number k is in candidateOrders exactly when some i in indices has "
                + "extensionCount zero and card(candidate(i)) = k."),
            Node("tadpole-arithmetic-number", "arithmeticNumber", DescribeRole.Definition,
                "arithmeticNumber is Finset.min′ of candidateOrders when that finset is nonempty "
                + "and is zero otherwise."),
            Node("tadpole-zero-indicator", "zeroIndicator", DescribeRole.Definition,
                "For b in ℕ, zeroIndicator(b) = Nat.div(1,1 + b)."),
            Node("tadpole-level-count", "levelCount", DescribeRole.Definition,
                "levelCount at k sums over i in indices. The summand is zeroIndicator of "
                + "extensionCount at i when card(candidate(i)) ≤ k, and zero otherwise."),
            Node("tadpole-outer-formula", "outerFormula", DescribeRole.Definition,
                "outerFormula at n is one plus the sum of zeroIndicator(levelCount(k)) over "
                + "k in Finset.Icc(1,n)."),
            Node("tadpole-tail-inclusion", "TailIncluded", DescribeRole.Definition,
                "TailIncluded(a,s,L,b,t,M) holds when L = 0. The other branch requires 0 < M, "
                + "b ≤ a, height(a,s,L − 1) ≤ height(b,t,M − 1), t dividing a − b, and either L = 1 "
                + "or t dividing s."),
            Node("tadpole-prefix-candidate", "prefixCandidate", DescribeRole.Definition,
                "For C a finset in Fin m, prefixCandidate(n,C,a,s,L) is the disjoint sum of C "
                + "and selectedTail(n,a,s,L)."),
            Node("tadpole-prefix-candidate-card", "prefixCandidate_card", DescribeRole.Theorem,
                "If 0 < s and every k < L satisfies 1 ≤ height(a,s,k) ≤ n, then "
                + "card(prefixCandidate(n,C,a,s,L)) = card(C) + L."),
            Node("tadpole-maximal-orders-candidate-orders", "maximalOrders_eq_candidateOrders", DescribeRole.Theorem,
                "Suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained "
                + "in an indexed candidate on Vertex(m,n). Then maximalOrders(m,n) equals candidateOrders "
                + "coerced to a set."),
            Node("tadpole-least-maximal-candidate-order", "isLeast_maximalOrders", DescribeRole.Theorem,
                "For a nonempty index family on Vertex(m,n), suppose every indexed candidate satisfies "
                + "IsDDD and every IsDDD finset is contained in an indexed candidate. Then arithmeticNumber "
                + "is the least element of maximalOrders(m,n)."),
            Node("tadpole-arithmetic-number-outer-formula", "arithmeticNumber_eq_outerFormula", DescribeRole.Theorem,
                "For a nonempty index family on Vertex(m,n), suppose every indexed candidate satisfies "
                + "IsDDD and every IsDDD finset is contained in an indexed candidate. If arithmeticNumber "
                + "is at most n + 1, it equals outerFormula at n."),
            Describe.Lean(
                DescribeId.Create("tadpole-candidate-extension-count"),
                DeclarationHandle.Create(Owner + "extensionCount_eq_arithmetic_sum"),
                H("An arithmetic sum for strict extensions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let indices be a finite set of indices of any type. Each i in indices specifies "
                        + "a set C(i) of labels in Fin m "
                        + "and the first Lᵢ terms of a tail progression with start aᵢ and positive step sᵢ. "
                        + "Assume that every selected height lies between 1 and n. The candidate is the "
                        + "disjoint union of its cycle part and tail labels, so its weight is |Cᵢ| + Lᵢ.")),
                    Paragraph(Text(
                        "For i in indices, sum over j in indices the product of three indicators. They "
                        + "test whether the weight at j exceeds the weight at i, whether C(i) ⊆ C(j), "
                        + "and whether TailIncluded holds. The sum equals FiniteCandidates.extensionCount "
                        + "at i for the prefixCandidate realizations, which counts indices "
                        + "whose candidates strictly contain the candidate at i. Two indices realizing "
                        + "the same strict superset each contribute one.")),
                    Paragraph(Text(
                        "The tail test always passes when Lᵢ = 0. For Lᵢ > 0 it requires Lⱼ > 0, "
                        + "aⱼ ≤ aᵢ, and the last height at i to be at most the last height at j. It also "
                        + "requires sⱼ to divide aᵢ − aⱼ, and if Lᵢ > 1 it requires sⱼ to divide sᵢ. "
                        + "The last height of a nonempty prefix at i is aᵢ + sᵢ(Lᵢ − 1)."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(description))), role);
}
