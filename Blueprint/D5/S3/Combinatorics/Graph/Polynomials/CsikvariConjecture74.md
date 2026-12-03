# Csikvári’s Conjecture 7.4

## Abstract

A two-edge matching has a smaller permutation Tutte product than the four-vertex path.

**Definition 1.1 (Proposed minimum).**

$$\forall k \in \mathbb{N},\; \forall G \in \mathrm{SimpleGraph}\left(\mathrm{Fin}\left(4 \times k\right)\right),\; \forall s \in \mathrm{Fin}\left(4 \times k\right) \to Bool,\; \mathrm{IsBipartition}\left(G, s\right) \Rightarrow \left((\forall v \in \mathrm{Fin}\left(4 \times k\right),\; \exists w \in \mathrm{Fin}\left(4 \times k\right),\; \mathrm{Adj}\left(G, v, w\right)) \Rightarrow \mathrm{objective}\left(\mathrm{proposed}\left(k\right), \mathrm{proposedSide}\left(k\right), \mathrm{vertexLabel}\left(k\right)\right) \le \mathrm{objective}\left(G, s, \mathrm{refl}\left(\mathrm{Fin}\left(4 \times k\right)\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.claim` (`✓ std3`).

*Citation.* Péter Csikvári (2026). *Around the Merino–Welsh conjecture: Improving Jackson's inequality*. DOI: [10.48550/arXiv.2502.19196](https://doi.org/10.48550/arXiv.2502.19196). URL: <https://arxiv.org/abs/2502.19196v2>.

*Commentary.*

The two fibers of the Boolean map s give the parts. IsBipartition requires every edge to cross these parts. The next premise gives every vertex a neighbor. A bijection with Fin of the vertex count represents a labeled graph on any finite carrier.

In Definition 2.1, a vertex is active when its rank exceeds the rank of every neighbor. For each permutation, the false and true fibers contribute the exponents of x and y, respectively. The evaluation sums these monomials and divides by the factorial of the vertex count. Ranks are zero-based and powers are natural, including a zero base raised to exponent zero.

The objective is the product of the evaluations at (2,0) and (0,2) with the given label. The proposed graph attaches a distinct new leaf to each vertex of the complete bipartite graph with parts of size k. The old vertices keep their parts and each leaf takes the opposite part. The label maps these vertices bijectively to Fin of 4k.

**Theorem 1.2 (Refutation at k = 1).**

$$\neg (\forall k \in \mathbb{N},\; \forall G \in \mathrm{SimpleGraph}\left(\mathrm{Fin}\left(4 \times k\right)\right),\; \forall s \in \mathrm{Fin}\left(4 \times k\right) \to Bool,\; \mathrm{IsBipartition}\left(G, s\right) \Rightarrow \left((\forall v \in \mathrm{Fin}\left(4 \times k\right),\; \exists w \in \mathrm{Fin}\left(4 \times k\right),\; \mathrm{Adj}\left(G, v, w\right)) \Rightarrow \mathrm{objective}\left(\mathrm{proposed}\left(k\right), \mathrm{proposedSide}\left(k\right), \mathrm{vertexLabel}\left(k\right)\right) \le \mathrm{objective}\left(G, s, \mathrm{refl}\left(\mathrm{Fin}\left(4 \times k\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Péter Csikvári (2026). *Around the Merino–Welsh conjecture: Improving Jackson's inequality*. DOI: [10.48550/arXiv.2502.19196](https://doi.org/10.48550/arXiv.2502.19196). URL: <https://arxiv.org/abs/2502.19196v2>.

*Commentary.*

The proposed graph at k = 1 has the path 2–0–1–3. The comparison graph has the two edges 2–0 and 1–3. Both graphs have parts {0,3} and {1,2}, and every vertex has a neighbor.

For the path, the activity pairs (1,0), (0,1), (2,0), (0,2), and (1,1) occur 4, 4, 5, 5, and 6 times among the 24 vertex orders. Each evaluation is (4·2 + 5·4)/24 = 7/6. For the matching, the pairs (2,0), (0,2), and (1,1) occur 6, 6, and 12 times, giving both evaluations equal to 1. Thus the product for the path exceeds the product for the matching by 13/36.

The Lean proof evaluates the two permutation averages over all 24 vertex orders. It transfers the matching to Fin 4 by reindexing the permutations along the label bijection, which preserves the activity counts in both parts.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/CsikvariConjecture74.result`
