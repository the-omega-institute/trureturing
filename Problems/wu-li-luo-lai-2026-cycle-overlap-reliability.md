---
slug: wu-li-luo-lai-2026-cycle-overlap-reliability
bibkey: wuliluolai2026reliability
doi: null
url: https://arxiv.org/html/2611.12302v1#S4.p1.1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Reliability/Cographic.cycleColumns_independent_iff
  - D5/S3/Combinatorics/Graph/Reliability/Hilbert.reliabilityH_coeff_le_finrank
  - D5/S3/Combinatorics/Graph/Reliability/CycleOverlap.graph_reliability_overlap
---

# Cycle overlap in all-terminal reliability bounds

## Problem

The first question in §4 of Wu, Li, Luo and Lai's *Upper bounds on all-terminal reliability polynomials in terms of cycle basis lengths* asks how the number and distribution of shared edges in a binary cycle basis can sharpen the bounds on the coefficients $H_i$. [arXiv:2611.12302v1, §4](https://arxiv.org/html/2611.12302v1#S4.p1.1) · [Preregistration #36471](https://github.com/the-omega-institute/trureturing/issues/36471)

## Motivation

For a connected multigraph with $m$ edge labels and $v$ vertices, write $d=m-v+1$. At a common edge failure probability $q$, the normalized polynomial $H(q)$ sums $q^{|S|}(1-q)^{d-|S|}$ over sets $S$ of labels whose deletion keeps the graph connected on all its vertices. The ordinary all-terminal reliability polynomial satisfies $R(q)=(1-q)^{v-1}H(q)$. The paper's $H_i$ are the ordinary power coefficients of $H(q)$.

## Gap

Theorem 1.2 bounds $H_i$ by the degree-$i$ coefficient of the product of $1+(|C|-1)q$ over all basis cycles $C$. Separate length factors give the same bound for bases with the same lengths even when paired cycles share different numbers of edges. The product below depends on which cycles are paired and how many labels each pair shares. [arXiv:2611.12302v1, Theorem 1.2](https://arxiv.org/html/2611.12302v1#S1.Thmtheorem2)

## Route

When deleting labels disconnects the graph, the cut of a surviving component gives a nonzero relation among the deleted columns because every cycle crosses the cut evenly. If the deletion preserves connectivity, each deleted nonloop edge closes a simple cycle with a surviving path, and a deleted loop supplies its own cycle. The resulting cycle meets the deleted set in just that label. Evaluating any column relation on the cycle isolates its coefficient because the basis rows span the binary cycle space. Thus the deleted columns are independent exactly when the deletion preserves connectivity.

In descending colex order, each independent set lies in the Boolean interval from the restriction face of its first containing column basis to that basis. The deletion weights sum within the interval to a single power of $q$ of degree equal to the size of the restriction face. Thus $H_i$ counts the restriction faces of size $i$. Ordered facet restrictions give a triangular expansion with independent restriction-face classes in degree $i$ of the cographic quotient over $\mathbb F_2$. This gives $H_i\leq\dim_{\mathbb F_2} A_i$.

The squarefree spanning argument and the matching into distinct basis cycles place the degree-$i$ piece in a sum of products of cycle edge spans. A singleton of length $c$ supplies at most $c-1$ linear generators by its cycle relation. In a pair of lengths $a,b$ sharing $t$ labels, each cycle has a label outside the other. Eliminating one such variable per cycle leaves all $t$ shared variables in both spanning lists. Their union has $a+b-t-2$ labels. Of the $(a-1)(b-1)$ ordered choices for a degree-two product, the two orders for every unordered pair of distinct shared labels give the same monomial. Keeping one order yields an upper bound of $(a-1)(b-1)-\binom{t}{2}$ on the dimension of the pair contribution. Products over blocks and sums over degree allocations give the coefficient bound.

## Falsifier

A finite connected labelled multigraph, a binary basis of simple cycles, and a partition of its indices into singletons and distinct pairs would contradict the theorem if some normalized coefficient exceeded the block product, some block-product coefficient exceeded the length-only product, or the difference in degree one between the two upper bounds differed from the sum of the paired overlap cardinalities.

## Evidence

The frozen principal theorem is `D5/S3/Combinatorics/Graph/Reliability/CycleOverlap.graph_reliability_overlap`. It covers any finite connected multigraph, including loops and distinct parallel edge labels, any finite binary basis of simple cycles, and any partition of its indices into singletons and pairs. The checked column-deletion equivalence is `Cographic.cycleColumns_independent_iff` and the checked Hilbert inequality is `Hilbert.reliabilityH_coeff_le_finrank`, both in the same reliability directory.

For each singleton of length $c$, use $1+(c-1)q$. Each pair of lengths $a,b$ sharing $t$ labels contributes

$
1+(a+b-t-2)q+\left((a-1)(b-1)-\binom{t}{2}\right)q^2.
$

Let $P$ be the product of those factors and $P_{\rm len}$ the length-only product. For every natural degree $i$, Lean proves $H_i\leq[q^i]P\leq[q^i]P_{\rm len}$. It also proves the factorization of $R$ and the exact degree-one defect

$
[q]P+\sum_{\{j,k\}\text{ a paired block}}|C_j\cap C_k|
=[q]P_{\rm len}.
$

Consequently any nonempty paired overlap makes the degree-one upper bound strictly smaller. The defect compares the two upper bounds.

### Second question in §4

> How can the lengths of the basis cycles and the cutset structure of the graph be used together to improve estimates for the numbers of deletable edge sets and spanning trees?

For the same graphs, bases and partitions, let $F_i$ count the sets of $i$ labels whose deletion leaves the graph connected on all vertices. Use $1+cz$ for a singleton of length $c$. In a pair of lengths $a,b$ and overlap size $t$, let $k$ count the distinct unordered two-element label sets that can supply one edge from each cycle and whose deletion disconnects the graph. Use the factor $1+(a+b-t)z+(ab-t-\binom{t}{2}-k)z^2$. Let $Q$ be the product and $Q_0$ its version with every $k=0$.

Lean proves $F_i\leq[z^i]Q\leq[z^i]Q_0$ for every $i$. Complementation identifies the size-$d$ connected deletions with the labelled spanning trees, so $[z^d]Q$ also bounds their count. Any paired block with $k>0$ gives strict improvement over $Q_0$ at degrees $2$ and $d$. The proof groups a cycle matching for each deletion into blocks. The block choices recover the deletion by union, which gives the counting injection. The theorem `TwoEdgeCuts.connected_deletions_and_spanning_trees_le_cut_product` addresses compatible two-edge cuts. Bounds using larger cutsets remain open here. [Published question, arXiv:2611.12302v1, §4](https://arxiv.org/html/2611.12302v1#S4.p1.1) · [Preregistration #36711](https://github.com/the-omega-institute/trureturing/issues/36711)

## Triage

Theorem, resolution **Proved** for the first question of §4 by the explicit pairwise refinement above. The bound uses the chosen within-pair overlaps. Optimizing the pairing or the basis and using overlap data from larger groups remain open here. The second question has the compatible two-edge result above. The third question has the weighted refinement below. [arXiv:2611.12302v1, §4](https://arxiv.org/html/2611.12302v1#S4.p1.1)

The source-bound Reg audit remains unfinished under CLAUDE.md §3.9. The 11 `DTR-Unregistered` observations cover the public theorems in `Cographic`, `Hilbert`, and `CycleOverlap`. They await compiled source-equivalence bindings and the associated registration evidence. [Reg audit #36558](https://github.com/the-omega-institute/trureturing/issues/36558)

The source-bound Reg audit for `TwoEdgeCuts.connected_deletions_and_spanning_trees_le_cut_product` remains unfinished. Six additional public audit targets also await compiled source-equivalence bindings and four-slot evidence. They are `Cographic.deletable_iff_connected`, `Cographic.exists_edgeEnds_of_mem_simpleGraph`, `Cographic.card_simple_edgeSet_le`, `Hilbert.binaryCycleBasis_card`, `CycleOverlap.coeff_mul_le`, and `CycleOverlap.mem_allBlockIndices`. [Reg audit #36756](https://github.com/the-omega-institute/trureturing/issues/36756)

### What the settlement shows

The unequal-probability question is proved by `D5/S3/Combinatorics/Graph/Reliability/UnequalProbabilities.weighted_reliability_event`. The theorem uses blocks whose index sets are pairwise disjoint and cover the basis indices, which includes the preregistered fixed partition into singletons and pairs of distinct indices. The theorem preserves the closed probability cube, actual spanning-connectivity correction, positive-mass strictness, and the exact odds factorization on the region where every probability is below one. The mass vanishes if the deletion includes an edge of failure probability zero or omits one of failure probability one. The squarefree coefficient theorem counts profile multiplicities by recovered failed-label union.

The declaration `UnequalProbabilities.exactReliability_eq_thinningProbability` identifies the sum with the probability of connectivity on the original vertices under the product of the independent Bernoulli laws. The theta application uses probabilities `(1/5, 2/5, 3/5, 4/5)`. Its paired basis consists of the two triangles through the shared path. Deleting the shared path disconnects the graph with mass `4/625`. Exact reliability and the corrected bound are `443/625`, and the raw bound is `447/625`. [Preregistration #36902](https://github.com/the-omega-institute/trureturing/issues/36902)

Eleven targets still need source-bound Reg evidence. In `UnequalProbabilities` they are `weighted_reliability_event`, `exactReliability_eq_thinningProbability`, `bound_eq_odds_sum`, `bound_eq_eval_squarefree_product`, `squarefree_local_product`, and `squarefree_coefficient_counts_profiles`. In `TwoEdgeCuts` they are `disconnected_mono`, `mem_part`, `mem_recover`, `profile_recovers`, and `profile_admissible`. `TwoEdgeCuts.mem_compatible` has a source-equivalence registration that reads `compatible A B` as `B` varies. [Reg audit #36999](https://github.com/the-omega-institute/trureturing/issues/36999)

## ASSUMED-UNVERIFIED

Coverage of earlier full texts and forward citations beyond the preregistration search remains unverified. [Preregistration #36471](https://github.com/the-omega-institute/trureturing/issues/36471)
