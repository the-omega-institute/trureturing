# The sharp two-layer bound for F5

## Abstract

On n vertices with n at least six, the greatest total for two layers avoiding exactly-two-color F5 is n choose 3.

**Theorem 1.1 (Maximum total for two layers).**

$$\forall n: \mathbb{N}, 6 \leq n \implies \operatorname{IsGreatest}\left(\{m: \mathbb{N} \mid \exists H: \operatorname{Fin}\left(2\right) \to \operatorname{KHypergraph}\left(3, \operatorname{Fin}\left(n\right)\right), \neg \operatorname{HasTwoColoredF5}\left(H\right) \land \sum_{i \in \operatorname{Fin}\left(2\right)} \left|\operatorname{edges}\left(\operatorname{H}\left(i\right)\right)\right| = m\}, \operatorname{choose}\left(n, 3\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.two_layer_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Jian Wang, Wenbin Wang, Weihua Yang (2026). *Hypergraph Turán problem of the generalized triangle with bounded matching number*. DOI: [10.37236/14444](https://doi.org/10.37236/14444). URL: <https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i4p18>.

*Commentary.*

For every natural number n at least six, the set consists of the totals of two 3-uniform layers on Fin n whose colored sum avoids an injective F5 with exactly two selected colors. IsGreatest asserts that n choose 3 is attained and bounds every feasible total. The complete layer at index 0 and the empty layer at index 1 attain the total. Every available edge copy in that family has color 0.

## Reduction to the union of the layers

Let U be the union of the two edge sets. A support edge is unused if it lies in no injective F5 in U. A triple is missing if it lies outside U. By fixedSupportMaximum, the colored total is at most the size of U plus the number of unused edges. The bound follows once the unused count is at most the missing count, since the support and missing triples partition all triples.

## The incidence count in six vertices

Fix six vertices T and count pairs of ambient unused and missing triples contained in T whose intersection has size one. For a triple anchor, its nine neighbors are a grid. The rows are the three vertices of the anchor and the columns are the three pairs of its complement in T. A cell is the union of its row vertex and column pair.

If the anchor is unused, at most one cell per column belongs to the support. Two support cells in that column share the complementary pair, and the anchor supplies the third edge of an injective F5. Thus each unused anchor has at least six missing neighbors.

For a missing anchor, label the columns xy, xz, yz and cycle the rows. For each row, take its xy and xz cells together with the yz cell in the next row. The first two cells share the row vertex and x, while the third joins y and z to the distinct next row vertex. These three triples form an injective F5 if present in the support. The three blocks partition the grid, and each has at most two unused triples. There are at most six unused neighbors of a missing anchor. Counting incidences by each endpoint and dividing by six bounds the local unused count by the local missing count.

## Averaging over six-sets

Sum the local comparison over all six-element sets. The two families counted locally are restrictions of the ambient unused and missing families. Each ambient triple appears in exactly (n minus 3) choose 3 of the six-sets. This factor is positive for n at least six and cancels, giving the comparison for U.

## References

- Truth anchor: `D5/S3/Combinatorics/Hypergraphs/WangWangYangF5TwoLayerMaximum.two_layer_maximum`
- Dependency: [D5/S3/Combinatorics/Hypergraphs/WangWangYangF5Refutation](WangWangYangF5Refutation.md)
