# A tree on two copies of a finite grid

## Abstract

Paired grids give bipartite trees with bounded root walks and controlled edge labels.

**Definition 1.1 (The paired-grid graph).**

$$\operatorname{T}(k,r,\ell ) : \operatorname{SimpleGraph}(\operatorname{Vertex}(k,r,\ell ))$$

*Formalization.* `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertex type has two copies A and B of the grid {0,…,r}^k and ℓ extra leaves. Join A(x) to B(x) at every grid point and B(x) to A(parent(x)) when x is nonzero. The parent decrements the first positive coordinate. Join each extra leaf to A(0).

**Theorem 1.2 (The paired grid is a tree).**

$$\forall  k,r,\ell  \in  \mathbb{N}, \operatorname{Tree}(\operatorname{T}(k,r,\ell ))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The paired edges and the parent edges give a route to the root, since every parent step reduces the sum of coordinates. The graph has one fewer edge than vertices.

**Theorem 1.3 (The number of vertices).**

$$|\operatorname{Vertex}(k,r,\ell )| = 2\times (r+1) ^{k} + \ell $$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.vertex_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each grid copy has (r+1)^k points. The extra leaves contribute ℓ further vertices.

**Theorem 1.4 (A uniform root walk bound).**

$$(0<k \land  0<r) \implies  \forall  v \in  \operatorname{Vertex}(k,r,\ell ), \exists  p \in  \operatorname{Walks}(\operatorname{root},v), \operatorname{length}(p) \leq  2\times k\times r$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.root_walks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a vertex in the first copy, each step to its parent takes two edges. To reach the second copy, one can use the parent edge in the reverse direction for a nonzero point, and the matching edge at zero.

**Theorem 1.5 (The tree exceeds the order bound for k minus one differences).**

$$(0<k \land  (4\times k+1)^{k-1}\leq r) \implies  (4\times k\times r+1)^{k-1} < |\operatorname{Vertex}(k,r,\ell )|$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.walk_count_lt_vertex_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base factor 4kr+1 is at most (4k+1)r once r is positive, and the threshold lets one absorb the factor (4k+1)^(k−1) into r. The two grid copies give the strict inequality.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.graph`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.isTree`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.root_walks`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.vertex_card`
- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/HaslegraveTree.walk_count_lt_vertex_card`
