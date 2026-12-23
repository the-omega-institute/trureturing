# The signed five-color Adinkra prism

## Abstract

The prism satisfies the graph conditions of Definition 3 and admits an explicit integral Smith reduction.

**Theorem 1.1 (Connected prism).**

$$(Connected\left(graph\right)) \land (\forall i \in Fin\left(8\right),\; rootRoute\left(i\right) = inl\left(i\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The endpoint of the specified horizontal route is the chosen first-layer vertex. That route starts at the base vertex and uses at most two horizontal edges. The matching then reaches the second layer.

**Theorem 1.2 (Adinkra graph laws).**

$$IsAdinkra\left(graph, step, sign, height\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.isAdinkra` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each color acts by a fixed-point-free involution. Two distinct colors commute and trace a square with four distinct vertices, and the product of its signs is negative. The height changes by one along each edge. The bipartition reverses between the two layers.

**Theorem 1.3 (Bicolor components).**

$$\forall c \in Fin\left(5\right),\; \forall d \in Fin\left(5\right),\; \forall v \in Vertex,\; \forall w \in Vertex,\; (Reachable\left(bicolorGraph\left(c, d\right), v, w\right)) \Leftrightarrow (\exists i \in Fin\left(4\right),\; square\left(c, d, v, i\right) = w)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.bicolor_reachable_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The four entries in the alternating walk are closed under both color steps, and each entry is reached along that walk. When the colors are distinct, the entries are pairwise distinct.

**Theorem 1.4 (Dash count on each bicolor square).**

$$\forall c \in Fin\left(5\right),\; \forall d \in Fin\left(5\right),\; \forall v \in Vertex,\; (c \ne d) \Rightarrow ((dashCount\left(c, d, v\right) = 1) \lor (dashCount\left(c, d, v\right) = 3))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.square_dash_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A dash means a negative sign. The two possible counts are one and three.

**Theorem 1.5 (Sum of the color adjacencies).**

$$C = sumColors\left(colorAdj\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.C_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first four color adjacencies sum to the two opposite diagonal blocks. The matching supplies the off-diagonal identities.

**Theorem 1.6 (Signed complete bipartite base).**

$$A = reindex\left(fromBlocks\left(0, H, transpose\left(H\right), 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.A_eq_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base is indexed by eight vertices via the canonical equivalence from the two parts of size four. The cross block is the binary-indexed sign matrix H.

**Theorem 1.7 (Integral signed Laplacian).**

$$L = 5 \cdot I - C$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.L_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The degree is five and C is the signed adjacency of the prism.

**Theorem 1.8 (Integral Smith certificate).**

$$(IsUnit\left(det\left(U\right)\right)) \land ((IsUnit\left(det\left(V\right)\right)) \land ((U \cdot L \cdot V = diagonal\left(smithFactors\right)) \land (\forall i \in Fin\left(16\right),\; \forall j \in Fin\left(16\right),\; (le\left(i, j\right)) \Rightarrow (Dvd\left(smithFactors\left(vertexOrderInverse\left(i\right)\right), smithFactors\left(vertexOrderInverse\left(j\right)\right)\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.integerSmith` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Explicit inverse matrices give invertible row and column operations. Multiplication reduces the matrix to the diagonal with eight ones followed by eight twenties.

**Theorem 1.9 (Weighted Laplacian of the prism).**

$$M = (X + 4) \cdot I - X \cdot mapC\left(colorAdj\left(prismColor\right)\right) + mapC\left(sumHorizontal\left(colorAdj\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.M_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only the fifth color contributes an indeterminate weight. Applying the polynomial constant map to the integral color matrices preserves their entries.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.A_eq_blocks`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.C_eq_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.L_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.M_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.bicolor_reachable_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.integerSmith`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.isAdinkra`
- Truth anchor: `D5/S3/Combinatorics/Graph/Adinkra/AdinkraPrismGraph.square_dash_count`
