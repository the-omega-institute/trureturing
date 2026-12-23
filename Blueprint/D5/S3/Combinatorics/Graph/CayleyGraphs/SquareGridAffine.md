# The lower bound in degree four

## Abstract

An induced square grid of side at least four in an admissible Cayley graph of degree four requires a host order at least the vertex count plus twice the side length.

Admissible means that the connection set omits zero and is closed under negation. Embedding means an injection that preserves and reflects adjacency. Card denotes cardinality.

**Theorem 1.1 (Host order in the degree-four case).**

$$\forall A \in Type,\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Fintype}\left(A\right)] \forall r \in \mathbb{N},\; 4 \le r \Rightarrow \forall S \in \operatorname{Finset}\left(A\right),\; \operatorname{Admissible}\left(S\right) \Rightarrow \operatorname{card}\left(S\right) = 4 \Rightarrow \forall f \in \operatorname{Embedding}\left(\operatorname{Grid}\left(r\right), \operatorname{Cayley}\left(S\right)\right),\; r(r + 2) \le \operatorname{card}\left(A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridAffine.card_ge_of_degree_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For degree-four hosts at sides at least four, an interior grid vertex uses every neighbor of its image. Squares and common-neighbor constraints force affine labels. The box of coordinate differences admits no kernel relation except the origin and possible corners. An injective square or tilted rectangle yields the bound.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridAffine.card_ge_of_degree_four`
- Dependency: [D5/S3/Combinatorics/Graph/Products/CayleyIndependence](../Products/CayleyIndependence.md)
