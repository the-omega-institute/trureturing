# Degree bounds for square-grid hosts

## Abstract

Counting edges leaving an induced square grid restricts the order and degree of a regular host.

Grid is the Cartesian product of a path with itself. Embedding means an injection that preserves and reflects adjacency. Regular means every vertex has the indicated degree, and card denotes cardinality. Admissible means that the connection set omits zero and is closed under negation.

**Definition 1.1 (Square grid).**

$$\forall r \in \mathbb{N},\; \operatorname{Grid}\left(r\right) = \operatorname{BoxProduct}\left(\operatorname{Path}\left(r\right), \operatorname{Path}\left(r\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.grid` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertices are pairs of positions on the path, and an edge changes exactly one coordinate along that path.

**Definition 1.2 (Darts leaving a vertex set).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall H \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableAdjacency}\left(H\right)] \forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{boundaryDarts}\left(H, S\right) = \operatorname{OutgoingDarts}\left(H, S\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.boundaryDarts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A dart is selected when its first vertex is in the set and its second vertex is outside.

**Theorem 1.3 (Regularity of an admissible Cayley graph).**

$$\forall A \in Type,\; [\operatorname{AddCommGroup}\left(A\right)] [\operatorname{Fintype}\left(A\right)] \forall S \in \operatorname{Finset}\left(A\right),\; \operatorname{Admissible}\left(S\right) \Rightarrow \operatorname{Regular}\left(\operatorname{Cayley}\left(S\right), \operatorname{card}\left(S\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.cayley_regular` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translating the finite symmetric connection set by a vertex gives its neighbor set. The exclusion of zero ensures there are no loops.

**Theorem 1.4 (Small regular hosts at side at least five).**

$$\forall r \in \mathbb{N},\; 5 \le r \Rightarrow \forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall d \in \mathbb{N},\; \forall f \in \operatorname{Embedding}\left(\operatorname{Grid}\left(r\right), H\right),\; \operatorname{Regular}\left(H, d\right) \Rightarrow \operatorname{card}\left(V\right) < r(r + 2) \Rightarrow d = 4 \lor (r = 5 \land \operatorname{card}\left(V\right) = 34 \land d = 5)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.small_regular_host` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the host order falls below the product of the side length and the side length plus two, the host has degree four or the side, order and degree are respectively 5, 34 and 5.

**Theorem 1.5 (Small regular hosts at side three).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall d \in \mathbb{N},\; \forall f \in \operatorname{Embedding}\left(\operatorname{Grid}\left(3\right), H\right),\; \operatorname{Regular}\left(H, d\right) \Rightarrow \operatorname{card}\left(V\right) < 15 \Rightarrow (\operatorname{card}\left(V\right) = 12 \land d = 4) \lor (\operatorname{card}\left(V\right) = 13 \land d = 4) \lor (\operatorname{card}\left(V\right) = 14 \land 4 \le d \land d \le 6)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.small_regular_host_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Below order 15 the options are orders 12 and 13 with degree four, or order 14 with degree from four through six.

**Theorem 1.6 (Small regular hosts at side four).**

$$\forall V \in Type,\; [\operatorname{Fintype}\left(V\right)] \forall H \in \operatorname{SimpleGraph}\left(V\right),\; \forall d \in \mathbb{N},\; \forall f \in \operatorname{Embedding}\left(\operatorname{Grid}\left(4\right), H\right),\; \operatorname{Regular}\left(H, d\right) \Rightarrow \operatorname{card}\left(V\right) < 24 \Rightarrow 20 \le \operatorname{card}\left(V\right) \land d = 4$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.small_regular_host_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Below order 24 the host has order at least 20 and degree four. The handshaking identity excludes order 23 with degree five.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.boundaryDarts`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.cayley_regular`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.grid`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.small_regular_host`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.small_regular_host_four`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/SquareGridDegree.small_regular_host_three`
- Dependency: [D5/S3/Combinatorics/Graph/Products/CayleyIndependence](../Products/CayleyIndependence.md)
