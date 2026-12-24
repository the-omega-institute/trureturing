# Democracy coefficients equal to one on an unbalanced graph

## Abstract

A weakly connected weighted directed graph on three vertices has forward and backward democracy coefficients both equal to one, although the graph is unbalanced.

**Definition 1.1 (Conjecture 3.6, second bullet).**

$$claim \Leftrightarrow (\forall n \in \mathbb{N}, \forall A \in \mathbb{R}^{n \times n}, (\forall i, j, 0 \le A\left(i, j\right)) \Rightarrow \left((\forall i, A\left(i, i\right) = 0) \Rightarrow \left((\operatorname{WeaklyConnected}\left(A\right)) \Rightarrow \forall g \in \mathbb{R}^{n}, \forall gamma \in \mathbb{R}^{n}, (\operatorname{IsForwardLevels}\left(A, g\right)) \Rightarrow \left((\operatorname{IsForwardLevels}\left(A^{T}, gamma\right)) \Rightarrow \left((\operatorname{forwardDemocracy}\left(A, g\right) = 1 \land \operatorname{forwardDemocracy}\left(A^{T}, gamma\right) = 1) \Leftrightarrow (\forall i, \operatorname{indeg}\left(A, i\right) = \operatorname{indeg}\left(A^{T}, i\right))\right)\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.claim` (`✓ std3`).

*Citation.* Giannis Moutsinas; Choudhry Shuaib; Weisi Guo; Stephen Jarvis (2021). *Graph hierarchy: a novel framework to analyse hierarchical structures in complex networks*. DOI: [10.1038/s41598-021-93161-4](https://doi.org/10.1038/s41598-021-93161-4). URL: <https://arxiv.org/abs/1908.04358v4>.

*Commentary.*

The second bullet of Conjecture 3.6 states that for a weakly connected directed graph, both democracy coefficients equal one if and only if the graph is balanced. The Lean statement quantifies over finite square matrices of nonnegative real weights with zero diagonal, where positive entries are the arcs. Weak connectivity is connectivity of the underlying undirected simple graph. For each pair of forward and backward levels g and gamma, Definition 3.1 requires each to minimize its Euclidean residual and have least Euclidean norm among the respective minimizers. Section 3 identifies backward quantities with forward quantities on the transposed graph. The two coefficients use Definition 3.2 on A and its transpose, and balance equates the weighted in-degrees in the two orientations at every vertex.

**Theorem 1.2 (An unbalanced three-vertex counterexample).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/moutsinas-2021-democracy-balance-equivalence` (refuted) by `D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"moutsinas-2021-democracy-balance-equivalence","declaration_gid":"D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Giannis Moutsinas; Choudhry Shuaib; Weisi Guo; Stephen Jarvis (2021). *Graph hierarchy: a novel framework to analyse hierarchical structures in complex networks*. DOI: [10.1038/s41598-021-93161-4](https://doi.org/10.1038/s41598-021-93161-4). URL: <https://arxiv.org/abs/1908.04358v4>.

*Commentary.*

Take the arc-weight matrix A with rows (0,7,1), (6,0,0), (0,1,0), using vertices 0, 1 and 2. Its weights are nonnegative, its diagonal vanishes, and the arcs from 0 to 1 and 0 to 2 give weak connectivity. Its weighted in-degree vector is (6,8,1) and its weighted out-degree vector is (8,6,1). In particular the graph is unbalanced at vertex 0.

Set g = (7,7,-14)/6. For B = A, the rows of M = lapT(B) are (6,-6,0), (-7,8,-1), (-1,0,1). For B equal to the transpose of A, the rows of M are (8,-7,-1), (-6,6,0), (0,-1,1). The residual vectors M g - d are respectively (-6,-9/2,-9/2) and (-9/2,-6,-9/2). In both cases M transposed times the residual is zero. Expanding the squares for any real vector x gives the squared residual at g plus the squared Euclidean norm of M(x-g), so g minimizes the residual for both matrices.

For a residual minimizer x, the squared norm of M(x-g) is zero. The first and third rows in the forward case, or the second and third rows in the transposed case, force the coordinates of x-g to agree. Since the coordinates of g sum to zero, for x = g + c(1,1,1) the squared norm of x is the squared norm of g plus 3c squared. Hence g has least norm among residual minimizers in both orientations and supplies both sets of hierarchical levels.

Each matrix has total arc weight 15. In A the nonzero weighted differences are -7/2 on 0 to 2 and 7/2 on 2 to 1, so their sum is zero. Transposition reverses their signs and again gives zero. Both democracy coefficients therefore equal 1 - 0/15 = 1. The unequal degrees at vertex 0 contradict the implication from both coefficients being one to balance.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/Hierarchy/MoutsinasBalanceRefutation.result`
- Dependency: [D5/S3/Combinatorics/Graph/HierarchyDemocracyRefutation](../HierarchyDemocracyRefutation.md)
