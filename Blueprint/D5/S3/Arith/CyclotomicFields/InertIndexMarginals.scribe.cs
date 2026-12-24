using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class InertIndexMarginalsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sorted marginal prefixes give the exact finite inert-tree minimum",
        H("Sorted marginal prefixes give the exact finite inert-tree minimum"), Blocks(
            Describe.Lean(DescribeId.Create("wss-marginal-prefix-optimum"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexMarginals.merged_prefix_minimum"),
                H("One cutoff certifies the minimum over every compatible allocation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On a finite index set, take two allocations with the same total prefix length. Assume every selected entry is at most the common cutoff and every entry added by a competing prefix is at least the cutoff. "
                    + "Writing P(n)=Σ_{j<n} m(j), `prefix_support` gives P(x)+τ(y−x)≤P(y) for integer marginals and integer τ under these inequalities. Summing over the finite index set cancels the terms linear in τ because the natural totals agree. For finite streams both allocations must lie within the stream capacities. "
                    + "The Lean theorem assumes the cutoff inequalities. The construction and source correspondence below are written proofs."))), DescribeRole.Theorem),
            ModelAndRecurrence(), FreeMarginals(), MergeAndComparison(), FiniteHorizon(), HistoricalEvaluator(), NestedWitnesses(), Resources(), Controls())));

    private static DocumentBlock ModelAndRecurrence() => new DocumentBlock.Section(H("Finite collision costs and their recurrence"), Blocks(
        Paragraph(Text(
            "The sorted-marginal solver is due to Wenlin Zhang (AlyciaBHZ). The original source contains the callable cost evaluator, the common-cutoff result, and auxiliary lemmas `fixed_and_marked_dominate`, `fixed_lookback`, `recursive_index_strict`, and `marked_root_cancellation`. They assume respectively weak child-increment inequalities, a slot injection, the resulting size inequality with c≥1 and positive size, and a pointwise split of the marked increment. "
            + "The current frozen marginal module contains `prefixCost`, its private step lemma, `prefix_support`, and `merged_prefix_minimum`. The historical auxiliary lemmas and all five solver definitions are absent from current DEV. "
            + "The recurrence, finite horizon, nested witnesses, and the uniform correctness argument for the historical program are written here. A Lean theorem connecting that program to the tree minimum remains open. "
            + "[Original Lean](https://github.com/the-omega-institute/trureturing/blob/0eca4e82f40bab846c44b0c5c1bb16baf17e7731/D5/S3/Arith/CyclotomicFields/InertIndexMarginals.lean) · "
            + "[Original Scribe](https://github.com/the-omega-institute/trureturing/blob/0eca4e82f40bab846c44b0c5c1bb16baf17e7731/Blueprint/D5/S3/Arith/CyclotomicFields/InertIndexMarginals.scribe.cs) · "
            + "[Current cutoff lemmas](https://github.com/the-omega-institute/trureturing/blob/d7fb41f6cbca595bfff326b8b3c930c78e17e29b/D5/S3/Arith/CyclotomicFields/InertIndexMarginals.lean#L20-L79)")),
        Paragraph(Text(
            "Use the finite word tree with integer q≥2, b=q² alphabet symbols, q fixed symbols and c=(b−q)/2 conjugate pairs of symbols. The involution acts coordinatewise on words. "
            + "At the marked root select N=2k+1 distinct leaves, the prescribed fixed leaf and k pairs of conjugate leaves. Each node has the load of its selected descendants, equal to its child sum. "
            + "A node of load x contributes B(x)=x(x−1)/2. The tree minimum μ_tree(q,N) counts only positive depths, equivalently one collision for each common nonempty prefix of each unordered pair of leaves. "
            + "[Finite word model](https://github.com/the-omega-institute/trureturing/blob/d7fb41f6cbca595bfff326b8b3c930c78e17e29b/Blueprint/D5/S3/Arith/CyclotomicFields/InertIndexCertificate.scribe.cs#L32-L53)")),
        Paragraph(Text(
            "At remaining depth d let U_d(k) be the minimum inclusive cost under one pair of conjugate parents with k leaves per parent, F_d(k) the inclusive cost under an unmarked fixed parent with k conjugate pairs, and G_d(k) the inclusive cost under a marked fixed parent with k pairs and the mark. Inclusive cost counts the parent nodes. "
            + "The capacity in U_d is b^d because any suffix under a free parent has its mate under the other parent. In F_d and G_d the pair capacity is C_d=(b^d−q^d)/2 because exactly q^d suffixes are fixed and the mark, when required, uses one of these fixed suffixes. "
            + "At d=0, U_0 has cost zero at k=0 and k=1, and F_0 and G_0 have cost zero at k=0. All entries beyond the corresponding capacities are infeasible.")),
        Paragraph(Text(
            "For d≥1 the following minima run over child loads x_s in pair units with Σ_s x_s=k, where each x_s is within its child's depth-(d−1) capacity. Write V_s for the cost of the indicated child type at that depth.")),
        Paragraph(Text(
            "`U_d(k) = 2B(k) + min Σ_s V_s(x_s)`, with b free child orbits. "
            + "`F_d(k) = B(2k) + min Σ_s V_s(x_s)`, with c free and q unmarked fixed children. "
            + "`G_d(k) = B(2k+1) + min Σ_s V_s(x_s)`, with c free, q−1 unmarked fixed and one marked fixed child.")),
        Paragraph(Text(
            "Under a free parent orbit, each child in the first parent has a mate in the second, giving b child orbits. Under a fixed parent the symbol involution gives the indicated c free orbits and q fixed children. "
            + "The child capacity sums are b·b^(d−1)=b^d and c·b^(d−1)+q·C_(d−1)=C_d, respectively. "
            + "Every configuration splits into one such child vector. Conversely, optimal child configurations for a feasible vector concatenate in disjoint prefixes, with mirrored free children and the mark in its prescribed fixed child. "
            + "This gives the same feasible allocation for every level and proves the recurrence by adding the parent cost."))));

    private static DocumentBlock FreeMarginals() => new DocumentBlock.Section(H("Free marginals from balanced radix prefixes"), Blocks(
        Paragraph(Text(
            "Write u_d(i)=U_d(i+1)−U_d(i), with zero-based i<b^d. Order the representative leaves by the integers 0,…,b^d−1, using their least-significant-first base-b digits padded to depth d under one parent, and mirror them under the mate. "
            + "A prefix of length r records a residue modulo b^r, so the first k leaves split as evenly as possible among those b^r bins. The balanced lower bound for integer loads of total k applies to each parent. Halving its doubled-cost readout and counting both parents gives optimality at each level simultaneously. "
            + "[Balanced residual and lower bound](https://github.com/the-omega-institute/trureturing/blob/d7fb41f6cbca595bfff326b8b3c930c78e17e29b/D5/S3/Arith/CyclotomicFields/InertIndexCertificate.lean#L21-L53)")),
        Paragraph(Text(
            "Adding leaf i collides with exactly ⌊i/b^r⌋ earlier leaves in its length-r bin under each parent. The r=0 term counts the parent and the r=d term is zero by distinctness. "
            + "Hence `u_d(i)=2 Σ_{0≤r<d} ⌊i/b^r⌋`, including the empty sum at d=0. For i<b^d this already equals `u(i)=2 Σ_{r≥0} ⌊i/b^r⌋`. "
            + "If i has base-b digits a_t and digit sum s_b(i), then the contribution of a_t to the floor sum is a_t(1+b+⋯+b^t). Summing gives `u(i)=2(bi−s_b(i))/(b−1)`. "
            + "The same floor sum gives u(0)=0 and u(i)=2i+u(⌊i/b⌋) for i>0."))));

    private static DocumentBlock MergeAndComparison() => new DocumentBlock.Section(H("The common cutoff and strict ordering"), Blocks(
        Paragraph(Text(
            "For each child type, a feasible length is the number of items chosen from its marginal stream. Tag each marginal by the child's outer slot and its zero-based index within the slot. "
            + "With nondecreasing streams, each slot's head is least among its remaining entries ordered by (value, slot, index). Choosing the smallest head therefore enumerates that order and selects a prefix in each slot. "
            + "The last value τ of the first m pops bounds every selected value from above and every unselected value from below, including entries tied with τ. Apply `merged_prefix_minimum` with x the selected lengths and y any capacity-bounded lengths of total m, extending the integer streams arbitrarily beyond capacity for the theorem's types. "
            + "It gives the minimum sum of child costs because each child cost is its marginal prefix sum starting at cost zero. For m=0 only the empty allocation is feasible. The (i+1)-st popped value is the increment of the child minimum from i to i+1.")),
        Paragraph(Text(
            "Write f_d and g_d for the inclusive marginals of F_d and G_d. At d=0 the streams are [0], [], [] for u_0, f_0, g_0. Pad missing entries by +∞ for comparison only. "
            + "Induct on d to compare child merges and show the inclusive streams are sorted. Pointwise increases in matched child slots can only raise an order statistic because they can only reduce the number of entries below a threshold. Adding slots can only lower it. "
            + "Compare the c+q slots for F to c+q copies of u_(d−1) and then to the b copies for U, since c+q≤b. Compare F to G by increasing one fixed slot from f_(d−1) to g_(d−1). "
            + "Thus the selected child increments are weakly ordered from U to F to G. The inclusive current-node increments at i are 2i, 4i+1, and 4i+3, respectively. "
            + "Adding them gives u_d(i)<f_d(i) wherever f_d(i) is finite and f_d(i)<g_d(i) wherever g_d(i) is finite. It also makes each inclusive stream strictly increasing on consecutive feasible indices, since the child increments themselves are nondecreasing. "
            + "This proves the comparisons used in the induction."))));

    private static DocumentBlock FiniteHorizon() => new DocumentBlock.Section(H("Strict look-back and finite stabilization"), Blocks(
        Paragraph(Text(
            "Suppose a full finite merge for F or G of length m selects j>0 items from one fixed slot. Its j-th value is strictly larger than each of the first j values of each free slot, by same-index domination and the ordering within a free slot. "
            + "Those free entries exist because the free capacity is at least the fixed capacity. Each precedes the j-th fixed entry. Map each of the j local indices in each of these c free slots and the chosen fixed slot to its pop position in the first m choices. "
            + "The positions are distinct, which supplies the injection for the historical count lemma and gives (c+1)j≤m. With ℓ=c+1≥2 and m>0 this gives j≤⌊m/ℓ⌋<m. "
            + "Cutting every fixed slot at ⌊m/ℓ⌋ hides only entries outside the selected prefix. At each of the first m steps the original winning tagged entry is still present at its slot's head, so the truncated merge makes the same decisions.")),
        Paragraph(Text(
            "Set D(0)=0 and D(m)=1+⌈log_ℓ m⌉ for m>0. For d≥D(m) the inequality b≥ℓ gives b^(d−1)≥m. The free child slots therefore contain at least m marginals, all given by the stable formula, and even one of these slots supplies enough capacity for a feasible fixed merge. "
            + "The first m entries of each free slot suffice since an m-item merge can use at most m entries from any one slot. For t=⌊m/ℓ⌋>0 we have ℓ·t≤m≤ℓ^(D(m)−1), so D(t)≤D(m)−1. When t=0 the fixed child prefixes are empty. "
            + "Induct simultaneously for F and G on m. At d−1 the required fixed prefixes of length t are feasible and independent of depth by induction. Together with the stable free prefixes this gives identical first m merge values and slot/index tags at every d≥D(m). "
            + "Adding the parent increments gives depth-independent inclusive prefixes. The empty case has zero cost at every depth.")),
        Paragraph(Text(
            "Every shallower feasible configuration extends to depth D(m) with the same cost by prolonging distinct leaves in their disjoint prefixes, using mirrored suffixes for pairs and the prescribed path for the mark. "
            + "The extended loads are at most one at every newly added node. The stable value is attained at depth D(m), bounds the shallower costs, and is the same minimum at all greater depths. Thus it gives the minimum over all finite depths."))));

    private static DocumentBlock HistoricalEvaluator() => new DocumentBlock.Section(H("Correspondence with the historical cost evaluator"), Blocks(
        Paragraph(Text(
            "The five definitions in the pinned Lean body compute the cost under the following written correspondence. The input `inertLocalIndex q n` has q,n of type Nat, with n=k. The guard q<2 returns `none` for q=0 or 1 at every k, including zero. "
            + "For all integers q≥2 the body uses b=q·q and c=(b−q)/2, which is integral since q(q−1) is even. The guard allows composite q and imposes no prime-power condition. "
            + "[Original callable body](https://github.com/the-omega-institute/trureturing/blob/0eca4e82f40bab846c44b0c5c1bb16baf17e7731/D5/S3/Arith/CyclotomicFields/InertIndexMarginals.lean#L115-L155)")),
        Paragraph(Text(
            "`popMin` returns `none` precisely when all slots are empty. Its recursion finds the winner of the remaining slots, preserves empty slots, and compares that winner's value y with the first available head x. "
            + "The test x≤y gives the earliest outer slot on equality. If x wins, the original remaining slots are kept. If y wins, the first slot is kept and the recursive update consumes just the winning head. "
            + "Induction on the outer list proves that this is the tagged decision above with the tag erased. `collect` repeats the pop, accumulating values by cons and reversing once to return them in pop order. It returns `none` only if heads run out before the requested count.")),
        Paragraph(Text(
            "`freeMarginals` folds over 0,…,k−1 with an array that holds the preceding values u(0),…,u(i−1). It pushes zero at i=0 and otherwise reads index ⌊i/b⌋<i and pushes 2i plus that value. "
            + "Every indexed read is in bounds because b≥4 and the accumulator has length i. Induction on i identifies its final list with the first k stable free marginals.")),
        Paragraph(Text(
            "`fixedStreams` starts with fuel=k and request m=k, and uses one recursive call for both fixed prefixes at t=⌊m/(c+1)⌋. At a positive request the fuel is at least m, so the decremented fuel is at least t and the positive zero-fuel failure case is unreachable. "
            + "The size-zero clause returns two empty lists even at zero fuel. The same length-k free list is used at each level. Each merge has at least one such slot, hence enough entries for m≤k pops. Extra free suffix entries beyond m cannot enter the first m pops. "
            + "The F merge has c free copies followed by q copies of the unmarked prefix. The G merge has c free copies, q−1 unmarked copies and the marked copy last. Thus both merges have c+q slots, three when q=2. "
            + "By the induction for the finite horizon, these lists suffice for the stable child cost increments. The two `zipIdx` passes index from zero and add 4i+1 and 4i+3, producing the inclusive f and g prefixes.")),
        Paragraph(Text(
            "If v_g(i) is the selected marked child increment, then g(i)=v_g(i)+4i+3 with v_g(i)≥0. In `inertLocalIndex` the natural subtraction g(i)−(4i+3) therefore recovers v_g(i) exactly. "
            + "Since Σ_{i<k}(4i+3)=B(2k+1), the sum returned by the body is the stable inclusive marked cost minus the root term, namely `some μ_tree(q,2k+1)`. "
            + "For valid q and k=0 the two empty prefixes yield `some 0`, the cost of the marked singleton even at depth zero."))));

    private static DocumentBlock NestedWitnesses() => new DocumentBlock.Section(H("Tagged choices give nested optimal leaves"), Blocks(
        Paragraph(Text(
            "To refine the cost calculation to a word witness, retain each popped slot and local index. Fix the order and representatives of the free orbits and the order of the fixed child labels, with the marked child last under a marked parent. "
            + "For a free subtree use the radix-ordered pairs above. At depth d in a fixed subtree, follow the tagged merge and, on pop (slot,i), take the i-th pair in that slot's depth-(d−1) order. Use the inherited mark in its prescribed child from the start. "
            + "This recursion on depth starts with no pairs under a fixed leaf and the one available pair under a free parent orbit at depth zero.")),
        Paragraph(Text(
            "By induction the earlier pops from each slot give exactly the preceding pairs of that child. Adding the next pair preserves distinctness within the slot, and other slots use disjoint prefixes. "
            + "Mirroring preserves conjugacy and the mark stays the unique fixed leaf. For each prefix the chosen child loads minimize the child sum by the cutoff proof, and each chosen child prefix realizes its own minimum by induction. "
            + "At a single depth d≥D(k), these choices give an optimal configuration for every j≤k with its own 2j+1 leaves. Subtracting the root contribution preserves optimality at each size. "
            + "The resulting list of configurations is nested by inclusion, and can be prolonged jointly to greater depths with zero added cost.")),
        Paragraph(Text(
            "For q=3, with fixed symbols 0,1,2 and free orbits ordered (3,4), (5,6), (7,8), the initial three free heads tie at zero. The first two tagged choices are (3,4) and (5,6). "
            + "Taking (3,4) alone at size one and taking both other pairs at size two also gives minimum costs, but these independent choices fail inclusion. "
            + "The historical `inertLocalIndex` returns only the cost. The tagged construction specifies a companion that produces words, and its correspondence uses the same head choices, including the equal-head rule."))));

    private static DocumentBlock Resources() => new DocumentBlock.Section(H("Integer operations and explicit word output"), Blocks(
        Paragraph(Text(
            "For k>0 the positive fixed requests are m_s=⌊k/(c+1)^s⌋ until the first zero. Repeated integer division by ℓ gives this formula by quotient and remainder. "
            + "There are 1+⌊log_ℓ k⌋ positive calls, with a single recursive call shared by both streams at each size. Each call makes 2m_s pops, and every pop visits all c+q outer positions, including empty slots. "
            + "There is constant head/tail work per position, a comparison when two nonempty heads compete, and at most linear rebuilding of the outer list. Inner tails are shared. Replication builds outer lists of references and append is linear in its left outer list at setup. "
            + "Collect uses cons and one reverse. Under Lean v4.35.0, `zipIdxTR` uses one conversion to an array and one fold, and map and sum are linear passes. "
            + "The free calculation uses constant-time array reads, amortized push on one unshared accumulator and one conversion to a list. "
            + "[Pinned array primitives](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Prelude.lean#L3430-L3482) · "
            + "[Array-to-list conversion](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Array/Basic.lean#L1478-L1485) · "
            + "[Pinned list operations](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/List/Basic.lean) · "
            + "[Pinned index traversal](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/List/Impl.lean#L552-L568)")),
        Paragraph(Text(
            "The work is `O(1+k+(c+q)Σ_s m_s)=O(1+(c+q)k)` since Σ_s m_s≤kℓ/(ℓ−1). The top call alone visits 2k(c+q) positions, giving Θ_q(k) for k>0. Empty input takes constant work. "
            + "In each fixed merge the (i+1)-st value is at most u(i), since one free slot alone has i+1 entries at most u(i). The bound u(i)≤2bi/(b−1) makes each inclusive marginal O_q(k+1), and the sums are O_q(k²+k). "
            + "These values use O(log(k+2)) bits for fixed q. The work count charges one operation per integer comparison, division or arithmetic operation and includes structural list and array work. For variable q the slot count is c+q=(q²+q)/2. Elapsed time and bit complexity have separate costs.")),
        Paragraph(Text(
            "The cost evaluator emits one integer for valid q. For the companion, one ordered list of pairs plus the mark describes all optimal prefixes at a common depth D. Writing its N=2k+1 words explicitly writes N·D digit slots, with D=D(k) a logarithmic sufficient depth for fixed q. "
            + "Printing separate copies of every configuration would duplicate those prefixes. The word-producing implementation would need its own accounting for routing, indexing and list construction. The historical source contains no such implementation or runtime measurement for it."))));

    private static DocumentBlock Controls() => new DocumentBlock.Section(H("Finite controls and scope of the minimum"), Blocks(
        Paragraph(Text(
            "Zhang's source evaluates q=2 at k=6 and k=8403, corresponding to N=13 and N=16807, with costs 16 and 47,018,132, also obtained by evaluating the original source with its Lean v4.35.0 pin. Zhang also reports 606 cost comparisons and 606 explicit nested witness prefixes against finite min-convolution, and the value 2,306,382,531 for q=2, N=117649 (k=58824). "
            + "The all-input written claim follows from the recurrence and the source correspondence. The evaluations check particular inputs. "
            + "[Original evaluations](https://github.com/the-omega-institute/trureturing/blob/0eca4e82f40bab846c44b0c5c1bb16baf17e7731/D5/S3/Arith/CyclotomicFields/InertIndexMarginals.lean#L150-L158) · "
            + "[Zhang's numerical report](https://github.com/the-omega-institute/trureturing/pull/42135)")),
        Paragraph(Text(
            "At q=2, k=6 the marked inclusive marginals are [3,8,13,18,23,29], summing to 94. The root term is B(13)=78, leaving 16. With 0,1 fixed, 2 and 3 paired, and the all-zero mark, the ordered depth-three pairs are "
            + "(200,300), (120,130), (210,310), (020,030), (220,330), (230,320). Together with 000 they give first-level loads (3,2,4,4) and distinct length-two prefixes, hence cost 16. "
            + "The written tree certificate independently obtains 16 with a balanced first level and one deeper collision. Its balanced baseline is 15, and meeting the two level minima independently fails the shared parent sums. "
            + "[Exact thirteen-leaf control](https://github.com/the-omega-institute/trureturing/blob/d7fb41f6cbca595bfff326b8b3c930c78e17e29b/Blueprint/D5/S3/Arith/CyclotomicFields/InertIndexCertificate.scribe.cs#L102-L115)")),
        Paragraph(Text(
            "The guarded digit scan for legal radix-b digits, initial state zero and positive odd N decides when the balanced baseline is attained. Its finite realization is a written proof in the digit Scribe. The Lean theorem `scan_correct` equates acceptance from m mod 2 with local compatibility from m under q≥2 and even M=b−q. The sorted marginal recurrence also gives the minimum at rejected sizes. "
            + "For the literal trap N=b(b−q+1)+(q−1), its minimum is the baseline plus q−1. For q=2,3,4,5 this gives costs 16, 205, 1290, 5338 at sizes 13, 65, 211, 529, respectively. "
            + "[Digit scan theorem](https://github.com/the-omega-institute/trureturing/blob/d7fb41f6cbca595bfff326b8b3c930c78e17e29b/D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.lean#L65-L92) · "
            + "[Finite realization and trap](https://github.com/the-omega-institute/trureturing/blob/d7fb41f6cbca595bfff326b8b3c930c78e17e29b/Blueprint/D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scribe.cs#L55-L90)")),
        Paragraph(Text(
            "The result is for the literal finite alphabet. Interpretation as a common index uses the separate conditional argument for a given reflection field and its stated degree, inertness and unramifiedness hypotheses. "
            + "The tree minimum supplies no field existence, class-field converse, Wall–Sun–Sun conclusion or compatible global generators across layers. "
            + "[Conditional field interpretation and lifting](https://github.com/the-omega-institute/trureturing/blob/d7fb41f6cbca595bfff326b8b3c930c78e17e29b/Blueprint/D5/S3/Arith/CyclotomicFields/InertIndexCertificate.scribe.cs#L117-L145)"))));
}
