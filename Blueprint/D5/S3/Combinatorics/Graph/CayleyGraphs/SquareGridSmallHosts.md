# Finite exclusions for square-grid hosts

## Abstract

An exhaustive induced-label search rules out the order-34 degree-five host at side five and establishes the lower bound at side three.

Admissible means that the connection set omits zero and is closed under negation. Embedding means an injection that preserves and reflects adjacency. Card denotes cardinality.

**Definition 1.1 (Connection pairs modulo 34).**

$$representatives = \operatorname{List}\left((1, 3), (1, 9), (1, 7), (1, 13), (2, 6), (2, 16), (2, 14), (2, 8), (1, 2), (1, 6), (1, 16), (1, 14), (1, 8), (1, 10), (1, 4), (1, 12)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.representatives` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each pair gives two opposite pairs of steps, together with the involution 17. The listed pairs suffice after multiplication by units and choices of sign and order.

**Theorem 1.2 (The order-34 exclusion).**

$$\forall A \in Type,\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Finite}\left(A\right)] \operatorname{card}\left(A\right) = 34 \Rightarrow \forall S \in \operatorname{Finset}\left(A\right),\; \operatorname{card}\left(S\right) = 5 \Rightarrow \operatorname{Admissible}\left(S\right) \Rightarrow \neg \operatorname{Nonempty}\left(\operatorname{Embedding}\left(\operatorname{Grid}\left(5\right), \operatorname{Cayley}\left(S\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.no_grid_embedding_order34` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite abelian group of order 34 is cyclic. Transporting the connection set to the cyclic group and checking the representative connections excludes an induced grid of side five.

**Theorem 1.3 (The side-three lower bound).**

$$\forall A \in Type,\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Finite}\left(A\right)] \forall S \in \operatorname{Set}\left(A\right),\; \operatorname{Admissible}\left(S\right) \Rightarrow \forall f \in \operatorname{Embedding}\left(\operatorname{Grid}\left(3\right), \operatorname{Cayley}\left(S\right)\right),\; 15 \le \operatorname{card}\left(A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.side_three_lower_bound_set` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The degree bounds restrict the smaller hosts. Small abelian group classification and complete searches rule out every remaining connection set.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.no_grid_embedding_order34`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.representatives`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridSmallHosts.side_three_lower_bound_set`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree](SquareGridDegree.md)
