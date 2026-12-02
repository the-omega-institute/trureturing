# Haslegrave's bipartite index gap and the attainable pairs

## Abstract

Every gap occurs on infinitely many bipartite trees and the attainable index pairs are classified.

**Theorem 1.1 (Exact indices of the paired-grid trees).**

$$(0<k \land  (4\times k+1)^{k-1}\leq r \land  \ell <k) \implies  (\operatorname{sum}(\operatorname{T}(k,r,\ell ))=k+1+\ell  \land  \operatorname{dif}(\operatorname{T}(k,r,\ell ))=k)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exact_indices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base-(r+1) code gives a separate injection for each upper bound. For sums, reflect the code in a constant on the second copy and use distinct values above that constant for the extra leaves. For differences, use twice the code and twice the code minus one on the two copies. A matching edge has length one and a parent edge has length 2(r+1)^i−1 in coordinate i. For the extra leaves use the first ℓ nonzero coordinate indices for lengths. The root degree and the bound from short walks prove the two reverse inequalities.

**Theorem 1.2 (Exact gap as the grid side varies).**

$$((4\times (2\times g+1)+1)^{2\times g}\leq r) \implies  \operatorname{dif}(\operatorname{T}(2\times g+1,r,0)) - \operatorname{ceil}(\operatorname{sum}(\operatorname{T}(2\times g+1,r,0))/2) = g$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.gap_of_paired_grid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With dimension 2g+1 and no added leaves, the sum index is 2g+2 and the difference index is 2g+1.

**Theorem 1.3 (Every nonnegative gap occurs).**

$$\forall  g \in  \mathbb{N}, \exists  G \in  \operatorname{FiniteGraphs}, \operatorname{Tree}(G) \land  \operatorname{Bipartite}(G) \land  \operatorname{dif}(G) - \operatorname{ceil}(\operatorname{sum}(G)/2) = g$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exists_bipartite_tree_exact_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use dimension 2g+1 and choose the side parameter equal to its threshold.

**Theorem 1.4 (Question 5.1 has an affirmative answer).**

$$\forall  B \in  \mathbb{N}, \exists  G \in  \operatorname{FiniteGraphs}, \operatorname{Tree}(G) \land  \operatorname{Bipartite}(G) \land  B < \operatorname{dif}(G) - \operatorname{ceil}(\operatorname{sum}(G)/2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exists_bipartite_tree_gap_gt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John Haslegrave (2023). *Sum index, difference index and exclusive sum number of graphs*. DOI: [10.1007/s00373-023-02624-0](https://doi.org/10.1007/s00373-023-02624-0). URL: <https://arxiv.org/abs/2104.06959v3>.

*Commentary.*

Haslegrave asks in Section 5, printed page 9, whether the difference index minus the ceiling of half the sum index can be arbitrarily large on bipartite graphs. Apply the exact-gap theorem at B+1. The bipartite sign-change bound makes the natural subtraction agree with signed subtraction. Natural division of the sum index plus one by two implements the ceiling.

**Theorem 1.5 (Infinitely many trees for each prescribed gap).**

$$\forall  g \in  \mathbb{N}, (\forall  i \in  \mathbb{N}, \operatorname{Tree}(\operatorname{T}_i) \land  \operatorname{Bipartite}(\operatorname{T}_i) \land  \operatorname{dif}(\operatorname{T}_i)-\operatorname{ceil}(\operatorname{sum}(\operatorname{T}_i)/2)=g) \land  (\forall  i,j \in  \mathbb{N}, i\neq j \implies  \neg (\operatorname{T}_i \sim  \operatorname{T}_j))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.pairwise_nonisomorphic_gap_trees` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each g set k=2g+1 and r₀=(4k+1)^(2g), and put T_i=T(k,r₀+i,0). The order 2(r₀+i+1)^k is strictly increasing in i, so two different indices give graphs with no isomorphism.

**Theorem 1.6 (Necessary conditions on both indices).**

$$\operatorname{Bipartite}(G) \implies  ((\operatorname{sum}(G)=0 \land  \operatorname{dif}(G)=0) \lor  (\operatorname{sum}(G)=1 \land  \operatorname{dif}(G)=1) \lor  (\operatorname{dif}(G)+1\leq \operatorname{sum}(G) \land  \operatorname{sum}(G)\leq 2\times \operatorname{dif}(G)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.bipartite_indices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An edgeless graph has both indices zero. Sum index one forces a nonempty matching with possible isolated vertices. For larger sum index the sign change and odd-center fold give the two bounds.

**Theorem 1.7 (Every admissible pair is realized by a tree).**

$$\forall  m,k \in  \mathbb{N}, ((m=0 \land  k=0) \lor  (m=1 \land  k=1) \lor  (k+1\leq m \land  m\leq 2\times k)) \implies  \exists  G \in  \operatorname{FiniteGraphs}, \operatorname{Tree}(G) \land  \operatorname{Bipartite}(G) \land  \operatorname{sum}(G)=m \land  \operatorname{dif}(G)=k$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exists_bipartite_tree_indices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the singleton for (0,0) and the single edge for (1,1). For the interval k+1 ≤ m ≤ 2k, add ℓ=m−k−1 leaves to the paired-grid tree of dimension k. Then ℓ<k, so the extra leaves reuse available differences.

**Theorem 1.8 (Classification of attainable pairs).**

$$\forall  m,k \in  \mathbb{N}, (\exists  G \in  \operatorname{FiniteGraphs}, \operatorname{Bipartite}(G) \land  \operatorname{sum}(G)=m \land  \operatorname{dif}(G)=k) \iff  ((m=0 \land  k=0) \lor  (m=1 \land  k=1) \lor  (k+1\leq m \land  m\leq 2\times k))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.bipartite_indices_attainable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Necessity holds on every finite bipartite graph and sufficiency already holds on finite bipartite trees. In the formula, a finite graph includes its finite vertex carrier, so the quantifier includes the carrier and the graph.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.bipartite_indices`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.bipartite_indices_attainable_iff`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exact_indices`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exists_bipartite_tree_exact_gap`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exists_bipartite_tree_gap_gt`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.exists_bipartite_tree_indices`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.gap_of_paired_grid`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveGap.pairwise_nonisomorphic_gap_trees`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/HaslegraveBipartiteInequalities](HaslegraveBipartiteInequalities.md)
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree](HaslegraveTree.md)
