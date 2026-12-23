using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class CandidateCoverageDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Arithmetic tail prefixes form a finite family of detour different-distance sets that covers every such set under inclusion, with an arithmetic count of strict candidate extensions.",
        H("Tail Prefixes, Coverage, and Strict Extensions of Tadpole Candidates"),
        Blocks(
            Paragraph(DefinitionDsl.Text(
                "The tadpole T(m,n) attaches an n-edge path to one vertex of the m-cycle. A detour "
                + "different-distance set, or DDD set, is a nonempty proper vertex set for which each "
                + "outside vertex has pairwise distinct detour distances to the selected vertices. "
                + "A candidate index consists of an admissible cycle part and either the empty-tail "
                + "parameters (0,1) or a start and odd step between 1 and n. The latter parameters "
                + "give the longest bounded tail prefix that passes the mixed tests.")),
            CoverageNode("tadpole-cycle-residue-part", "cycleResiduePart", DescribeRole.Definition,
                "cycleResiduePart(m,a,q) filters all x in Fin m by x.val % q = a."),
            CoverageNode("tadpole-admissible-cycle-parts", "admissibleCycleParts", DescribeRole.Definition,
                "admissibleCycleParts(m) is the union of all singleton labels, the pairs of opposite "
                + "val parity when m is even, and cycleResiduePart(m,a,q) for values a,q of labels "
                + "in Fin m where 1 ≤ a < q, q > 1 is an odd divisor of m, and Nat.div(m,q) ≥ 3."),
            CoverageNode("tadpole-candidate-tail-parameters", "candidateTailParameters", DescribeRole.Definition,
                "candidateTailParameters(n) contains (0,1) and all pairs (a,s) with 1 ≤ a,s ≤ n "
                + "and s % 2 = 1."),
            CoverageNode("tadpole-candidate-index", "CandidateIndex", DescribeRole.Definition,
                "CandidateIndex(m) has fields cycle of type Finset (Fin m), and start and step "
                + "of type ℕ. Equality is decidable."),
            CoverageNode("tadpole-candidate-indices", "candidateIndices", DescribeRole.Definition,
                "candidateIndices(m,n) takes the product of admissibleCycleParts(m) and "
                + "candidateTailParameters(n), then maps (C,(a,s)) to the CandidateIndex with "
                + "cycle C, start a and step s."),
            CoverageNode("tadpole-candidate-length", "candidateLength", DescribeRole.Definition,
                "candidateLength(n,i) is zero if i.start = 0. Otherwise, writing a = i.start "
                + "and s = i.step, it sums over 0 ≤ j < heightBound(n,a,s) the product over "
                + "0 ≤ k ≤ j of the MixedTests indicators at height(a,s,k), using i.cycle, "
                + "cycleDistance, and cycleDepth. TailPrefix.longestPrefix_eq_sum_prod "
                + "identifies this sum with the first failure index or the bound if every test passes."),
            CoverageNode("tadpole-candidate-realization", "candidate", DescribeRole.Definition,
                "candidate(n,i) = prefixCandidate(n,i.cycle,i.start,i.step,candidateLength(n,i))."),
            CoverageNode("tadpole-candidate-valid-prefix", "candidate_prefix_valid", DescribeRole.Theorem,
                "For i in candidateIndices(m,n), i.step is positive and every k < candidateLength(n,i) "
                + "satisfies 1 ≤ height(i.start,i.step,k) ≤ n."),
            CoverageNode("tadpole-candidate-cardinality", "candidate_card", DescribeRole.Theorem,
                "For i in candidateIndices(m,n), card(candidate(n,i)) = card(i.cycle) + candidateLength(n,i)."),
            CoverageNode("tadpole-candidate-indices-nonempty", "candidateIndices_nonempty", DescribeRole.Theorem,
                "For m ≥ 3 and n ≥ 1, candidateIndices(m,n) is nonempty."),
            CoverageNode("tadpole-maximal-candidate-attached-path", "exists_maximal_candidate_card_tail_add_one",
                DescribeRole.Theorem,
                "For m ≥ 3 and n ≥ 1, some i in candidateIndices(m,n) satisfies "
                + "Maximal IsDDD (candidate(n,i)) and card(candidate(n,i)) = n + 1."),
            Describe.Lean(
                DescribeId.Create("tadpole-indexed-candidate-is-ddd"),
                DeclarationHandle.Create(Owner + "candidate_isDDD"),
                H("Every indexed candidate is a DDD set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For m ≥ 3 and any natural tail length n, every i in candidateIndices(m,n) "
                        + "satisfies IsDDD(candidate(n,i)). The admissible cycle part is nonempty and proper. "
                        + "It contains the cycle observers that tie two selected cycle vertices, and its "
                        + "selected vertices have distinct detour distances from the attachment. The "
                        + "odd-step tail prefix contains the tail observers that tie two selected tail "
                        + "vertices. The mixed tests ensure that any observer tying a selected cycle "
                        + "vertex and a selected tail vertex is also selected."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tadpole-ddd-set-candidate-superset"),
                DeclarationHandle.Create(Owner + "exists_candidate_superset"),
                H("Every DDD set is contained in an indexed candidate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For m ≥ 3 and n ≥ 1, every finset S in Vertex(m,n) with IsDDD(S) is contained "
                        + "in candidate(n,i) for some i in candidateIndices(m,n). If S lies entirely on the tail, "
                        + "use the full attached path including the cycle attachment vertex. Otherwise "
                        + "the cycle part of S is admissible and is kept. Use the empty-tail index if S "
                        + "has no tail vertices. A nonempty selected tail is a bounded odd-step prefix, "
                        + "with step 1 available for a singleton. Its mixed observer conditions show "
                        + "that each term passes the tests, so the longest passing prefix with the same "
                        + "start and step contains it."))),
                DescribeRole.Theorem),
            CandidateHelperNode("tadpole-progression-height", "height", DescribeRole.Definition,
                "For natural numbers a,s,k, height(a,s,k) = a + k · s."),
            CandidateHelperNode("tadpole-progression-bound", "heightBound", DescribeRole.Definition,
                "For natural numbers n,a,s, heightBound(n,a,s) = 1 + Nat.div(n − a,s), using natural "
                + "subtraction and division."),
            CandidateHelperNode("tadpole-progression-bound-spec", "index_lt_heightBound_iff", DescribeRole.Theorem,
                "If 1 ≤ a ≤ n and 0 < s, then k < heightBound(n,a,s) exactly when "
                + "1 ≤ height(a,s,k) ≤ n."),
            CandidateHelperNode("tadpole-selected-tail", "selectedTail", DescribeRole.Definition,
                "selectedTail(n,a,s,L) filters the labels i in Fin n to those whose i.val + 1 "
                + "belongs to the image of Finset.range(L) under height(a,s)."),
            CandidateHelperNode("tadpole-selected-tail-membership", "mem_selectedTail_iff", DescribeRole.Theorem,
                "A label i in Fin n belongs to selectedTail(n,a,s,L) if and only if some k < L "
                + "satisfies i.val + 1 = height(a,s,k)."),
            CandidateHelperNode("tadpole-selected-tail-zero", "selectedTail_zero", DescribeRole.Theorem,
                "selectedTail(n,a,s,0) is empty for all natural n,a,s."),
            CandidateHelperNode("tadpole-mixed-cycle-test", "CycleTest", DescribeRole.Definition,
                "For C a finset in Fin m, CycleTest(C,D,R,i) requires D(x,u) ≠ R(x) + i for every "
                + "u in C and x in Fin m outside C. Here D is a two-label and R a one-label "
                + "natural-valued function."),
            CandidateHelperNode("tadpole-mixed-tail-test", "TailTest", DescribeRole.Definition,
                "TailTest(a,s,R,i) requires that if R < i and i % 2 = R % 2, then R + 2a ≤ i "
                + "and 2s divides i − R − 2a, with natural-number arithmetic."),
            CandidateHelperNode("tadpole-mixed-tests", "MixedTests", DescribeRole.Definition,
                "MixedTests(C,D,R,a,s,i) requires both CycleTest(C,D,R,i) and TailTest(a,s,R(u),i) "
                + "for every u in C."),
            CandidateHelperNode("tadpole-prefix-observer-tests", "mixedTests_on_prefix_iff", DescribeRole.Theorem,
                "If 1 ≤ a ≤ n, 0 < s and L ≤ heightBound(n,a,s), every k < L passes MixedTests "
                + "at height(a,s,k) exactly when both mixed observer conditions hold. For each u in C "
                + "and i in selectedTail(n,a,s,L), any x in Fin m with D(x,u) = R(x) + (i.val + 1) "
                + "must belong to C, and any j in Fin n with i.val + 1 = R(u) + 2 · (j.val + 1) "
                + "must belong to selectedTail(n,a,s,L)."),
            CandidateHelperNode("tadpole-first-failure", "firstFailure", DescribeRole.Definition,
                "For a decidable predicate pass on the naturals, firstFailure(N,pass) is Finset.min′ "
                + "of the failing indices in Finset.range(N) together with the sentinel N."),
            CandidateHelperNode("tadpole-longest-prefix", "longestPrefix", DescribeRole.Definition,
                "longestPrefix(C,D,R,n,a,s) is firstFailure with bound heightBound(n,a,s) and "
                + "predicate k ↦ MixedTests(C,D,R,a,s,height(a,s,k))."),
            CandidateHelperNode("tadpole-longest-prefix-spec", "longestPrefix_spec", DescribeRole.Theorem,
                "The length returned by longestPrefix is at most heightBound(n,a,s). All earlier "
                + "indices pass the mixed tests, and the index at that length fails if it is "
                + "below heightBound(n,a,s)."),
            CandidateHelperNode("tadpole-longest-prefix-upper-test", "le_longestPrefix_iff", DescribeRole.Theorem,
                "L ≤ longestPrefix(C,D,R,n,a,s) exactly when L ≤ heightBound(n,a,s) and every "
                + "index k < L passes MixedTests(C,D,R,a,s,height(a,s,k))."),
            Describe.Lean(
                DescribeId.Create("tadpole-tail-prefix-sum-product"),
                DeclarationHandle.Create(Owner + "longestPrefix_eq_sum_prod"),
                H("Counting the consecutive passing indices"),
                StatementSource.FromAuthor(Disp(PrefixFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "Fix a set C of cycle labels in Fin m, a function D from pairs of labels to natural "
                        + "numbers, and a natural-valued function R on cycle labels. For natural n, a and s, "
                        + "set N = 1 + (n − a) / s using natural-number subtraction and division. At "
                        + "height h = a + ks let P(k) indicate that both mixed tests pass. The cycle test "
                        + "requires D(x,u) ≠ R(x) + h for every u in C and x outside C. The tail test "
                        + "requires h ≥ R(u) + 2a and 2s to divide h − R(u) − 2a for every u in C for "
                        + "which h exceeds R(u) and has the same parity as R(u).")),
                    Paragraph(DefinitionDsl.Text(
                        "The prefix length is the sum over 0 ≤ j < N of the product of P(k) over "
                        + "0 ≤ k ≤ j. If the first failure is at index L, the product is one exactly "
                        + "for j < L, since every later product includes the failing factor. If every "
                        + "test passes, all N products contribute one. When 1 ≤ a ≤ n and s > 0, "
                        + "the bound N counts the progression terms of heights from 1 through n."))),
                DescribeRole.Theorem),
            Paragraph(DefinitionDsl.Text(
                "The definitions in FiniteCandidates take a finset of indices and a map candidate "
                + "from indices to finsets of elements with decidable equality.")),
            CandidateHelperNode("tadpole-maximal-candidates", "maximalCandidates", DescribeRole.Definition,
                "maximalCandidates filters the distinct members of indices.image(candidate) to those "
                + "with no strict superset in that image."),
            CandidateHelperNode("tadpole-extension-count", "extensionCount", DescribeRole.Definition,
                "extensionCount at i sums one over each j in indices with candidate(i) ⊆ candidate(j) "
                + "and card(candidate(i)) < card(candidate(j)), and zero over the other indices."),
            CandidateHelperNode("tadpole-candidate-orders", "candidateOrders", DescribeRole.Definition,
                "candidateOrders is the image of maximalCandidates under Finset.card."),
            CandidateHelperNode("tadpole-candidate-orders-membership", "mem_candidateOrders_iff", DescribeRole.Theorem,
                "A natural number k is in candidateOrders exactly when some i in indices has "
                + "extensionCount zero and card(candidate(i)) = k."),
            CandidateHelperNode("tadpole-arithmetic-number", "arithmeticNumber", DescribeRole.Definition,
                "arithmeticNumber is Finset.min′ of candidateOrders when that finset is nonempty "
                + "and is zero otherwise."),
            CandidateHelperNode("tadpole-zero-indicator", "zeroIndicator", DescribeRole.Definition,
                "For b in ℕ, zeroIndicator(b) = Nat.div(1,1 + b)."),
            CandidateHelperNode("tadpole-level-count", "levelCount", DescribeRole.Definition,
                "levelCount at k sums over i in indices. The summand is zeroIndicator of "
                + "extensionCount at i when card(candidate(i)) ≤ k, and zero otherwise."),
            CandidateHelperNode("tadpole-outer-formula", "outerFormula", DescribeRole.Definition,
                "outerFormula at n is one plus the sum of zeroIndicator(levelCount(k)) over "
                + "k in Finset.Icc(1,n)."),
            CandidateHelperNode("tadpole-tail-inclusion", "TailIncluded", DescribeRole.Definition,
                "TailIncluded(a,s,L,b,t,M) holds when L = 0. The other branch requires 0 < M, "
                + "b ≤ a, height(a,s,L − 1) ≤ height(b,t,M − 1), t dividing a − b, and either L = 1 "
                + "or t dividing s."),
            CandidateHelperNode("tadpole-prefix-candidate", "prefixCandidate", DescribeRole.Definition,
                "For C a finset in Fin m, prefixCandidate(n,C,a,s,L) is the disjoint sum of C "
                + "and selectedTail(n,a,s,L)."),
            CandidateHelperNode("tadpole-prefix-candidate-card", "prefixCandidate_card", DescribeRole.Theorem,
                "If 0 < s and every k < L satisfies 1 ≤ height(a,s,k) ≤ n, then "
                + "card(prefixCandidate(n,C,a,s,L)) = card(C) + L."),
            CandidateHelperNode("tadpole-maximal-orders-candidate-orders", "maximalOrders_eq_candidateOrders", DescribeRole.Theorem,
                "Suppose every indexed candidate satisfies IsDDD and every IsDDD finset is contained "
                + "in an indexed candidate on Vertex(m,n). Then maximalOrders(m,n) equals candidateOrders "
                + "coerced to a set."),
            CandidateHelperNode("tadpole-least-maximal-candidate-order", "isLeast_maximalOrders", DescribeRole.Theorem,
                "For a nonempty index family on Vertex(m,n), suppose every indexed candidate satisfies "
                + "IsDDD and every IsDDD finset is contained in an indexed candidate. Then arithmeticNumber "
                + "is the least element of maximalOrders(m,n)."),
            CandidateHelperNode("tadpole-arithmetic-number-outer-formula", "arithmeticNumber_eq_outerFormula", DescribeRole.Theorem,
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
                    Paragraph(DefinitionDsl.Text(
                        "Let indices be a finite set of indices of any type. Each i in indices specifies "
                        + "a set C(i) of labels in Fin m "
                        + "and the first Lᵢ terms of a tail progression with start aᵢ and positive step sᵢ. "
                        + "Assume that every selected height lies between 1 and n. The candidate is the "
                        + "disjoint union of its cycle part and tail labels, so its weight is |Cᵢ| + Lᵢ.")),
                    Paragraph(DefinitionDsl.Text(
                        "For i in indices, sum over j in indices the product of three indicators. They "
                        + "test whether the weight at j exceeds the weight at i, whether C(i) ⊆ C(j), "
                        + "and whether TailIncluded holds. The sum equals FiniteCandidates.extensionCount "
                        + "at i for the prefixCandidate realizations, which counts indices "
                        + "whose candidates strictly contain the candidate at i. Two indices realizing "
                        + "the same strict superset each contribute one.")),
                    Paragraph(DefinitionDsl.Text(
                        "The tail test always passes when Lᵢ = 0. For Lᵢ > 0 it requires Lⱼ > 0, "
                        + "aⱼ ≤ aᵢ, and the last height at i to be at most the last height at j. It also "
                        + "requires sⱼ to divide aᵢ − aⱼ, and if Lᵢ > 1 it requires sⱼ to divide sᵢ. "
                        + "The last height of a nonempty prefix at i is aᵢ + sᵢ(Lᵢ − 1)."))),
                DescribeRole.Theorem))));

    private static DocumentBlock CoverageNode(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(description))), role);

    private static Formula PrefixFormula()
    {
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var m = F.Id("m");
        var n = F.Id("n");
        var a = F.Id("a");
        var s = F.Id("s");
        var c = F.Id("C");
        var distance = F.Id("D");
        var depth = F.Id("R");
        var j = F.Id("j");
        var k = F.Id("k");
        var fin = Call("Fin", m);
        var test = Call("MixedTests", c, distance, depth, a, s, Call("height", a, s, k));
        var prefixProduct = Over(Prod, k, Add(j, D(1)), Call("ite", test, D(1), D(0)));
        var equation = Equal(Call("longestPrefix", c, distance, depth, n, a, s),
            Over(Sum, j, Call("heightBound", n, a, s), prefixProduct));
        return All(m, nat, All(c, Call("Finset", fin),
            All(distance, new Formula.TypeArrow(fin, new Formula.TypeArrow(fin, nat)),
                All(depth, new Formula.TypeArrow(fin, nat),
                    All(Seq(n, Comma, Sp, a, Comma, Sp, s), nat, equation)))));
    }

    private static Formula Over(Formula op, Formula index, Formula bound, Formula body)
    {
        var range = new Formula.Apply(Seq(Operatorname, Grp(F.Id("Finset"), Dot, F.Id("range"))), [bound]);
        return Seq(new Formula.Subscript(op, Seq(index, Sp, InMacro, Sp, range)), Sp, body);
    }

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Parenthesized(Seq(variable, Colon, Sp, type)), Comma, Sp, body);

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static DocumentBlock CandidateHelperNode(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(DefinitionDsl.Text(description))), role);
}
