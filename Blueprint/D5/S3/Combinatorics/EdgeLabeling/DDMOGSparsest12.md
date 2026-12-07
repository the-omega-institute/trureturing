# Minimum arc count of a connected DDMOG at order 12

## Abstract

The minimum arc count of a connected DDMOG on twelve vertices is 19.

**Theorem 1.1 (The connected minimum at order 12 is 19).**

$$\operatorname{IsLeast}\left(\{m : Nat | \exists D \in \operatorname{Digraph}\left(\operatorname{Fin}\left(12\right)\right),\; \exists f \in \operatorname{Fin}\left(12\right) \to Int,\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \land \left(\operatorname{Connected}\left(\operatorname{U}\left(D\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(D, f\right) \land \operatorname{edgeCount}\left(D\right) = m\right)\right)\}, 19\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12.connectedArcCounts12_isLeast` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-ddmog-order-12` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12.connectedArcCounts12_isLeast`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-ddmog-order-12","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12.connectedArcCounts12_isLeast","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks for the connected minimum arc count at each order and when it differs from MS(n). Definition 1.13 takes MS(n) over difference distance magic oriented graphs with no isolated vertices. Theorem 1.14 and Table 2 give MS(12) = 18. The preceding paragraph reports that the authors found no connected example attaining that value at order 12. The connected minimum exceeds it by one.

If connectedness is dropped and isolated vertices are allowed, the edgeless digraph has zero arcs and satisfies the labeling predicate. Label index i by i + 1. The incoming and outgoing sums are empty at every vertex, and zero is the least possible natural arc count.

The underlying simple graph U(D) is Digraph.toSimpleGraphInclusive. Asymmetry excludes loops and opposite arcs. The labels are the integers 1 through 12, each used once. The vertex weight is the incoming label sum minus the outgoing label sum. Every common weight is zero here because the sum of the vertex weights multiplied by their labels cancels arc by arc and the label sum is positive. Relabeling the vertices by Fin(12) preserves all hypotheses and the arc count.

Connectedness gives positive degree at every vertex. The degree-sum bound 3n at most 2m and its cubic equality criterion then force any example with fewer than 19 arcs to have exactly 18 arcs and degree three at every vertex. At a cubic vertex the incoming and outgoing neighbor sets have sizes one and two. Balance equates the singleton label to the sum of the two other positive labels. Ordering those two labels gives a row x, y, x + y with 1 at most x, x less than y, and x + y at most 12. The row omits the vertex's own label. Neighbor membership is symmetric between rows.

The proof reuses order-24 declarations. The neighbor partition uses DDMOGSparsest24.underlying_adj_iff to identify the union of the two directed neighbor sets. The cubic row construction uses DDMOGSparsest24.weight_eq_zero. The 18-arc reduction and the final lower bound use DDMOGSparsest24.three_mul_card_le_two_mul_edgeCount.

The search assigns one legal row to each label. It retains every assignment with symmetric membership since each chosen row agrees with every row in its prefix. Filtering the remaining row pools after each assignment gives the same ordered list as testing the prefix at each step. An empty remaining pool has no completions. The twenty possible first rows split into five consecutive groups of four, giving 3, 5, 5, 6, and 5 completions. Each of the 24 assignments has a set containing label 1, omitting some label, and closed under all its rows. The inverse image of that set is closed under underlying adjacency. Any walk from label 1 stays in it, contradicting connectedness to the omitted label.

For attainment, use indices 0 through 11 with label i + 1 at index i. The 19 arcs in index coordinates are listed below.

(1,0), (1,10), (10,9), (7,10), (9,2), (9,7), (0,2), (0,7), (2,4), (2,5), (3,4), (3,6), (4,6), (5,11), (6,8), (8,0), (8,5), (11,1), (11,3).

The pairs are distinct and have no loops or opposites. The incoming and outgoing label sums both equal 11, 12, 11, 12, 7, 12, 9, 11, 7, 11, 10, 6 in index order. Starting at 0, each of the following underlying edges adds a new vertex to the reached set.

(0,1), (0,2), (0,7), (0,8), (1,10), (1,11), (2,9), (2,4), (2,5), (8,6), (11,3). The witness gives feasibility at 19. The exclusion of all smaller counts gives leastness.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest12.connectedArcCounts12_isLeast`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24](DDMOGSparsest24.md)
