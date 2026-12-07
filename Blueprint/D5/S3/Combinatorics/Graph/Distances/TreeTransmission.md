# Tree transmission changes and threshold bounds

## Abstract

Tree transmission changes and threshold bounds.

**Definition 1.1 (The unique tree path).**

$$\forall ( V : \operatorname{Type} ) , \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( h : \operatorname{IsTree} ( G ) ) , \forall ( u x : V ) , \operatorname{treePath} ( h , u , x ) = \operatorname{uniquePath} ( G , u , x )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.treePath` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the chosen witness of the tree's unique path property between the two vertices.

**Theorem 1.2 (The chosen walk is a path).**

$$\forall ( V : \operatorname{Type} ) , \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( h : \operatorname{IsTree} ( G ) ) , \forall ( u x : V ) , \operatorname{IsPath} ( \operatorname{treePath} ( h , u , x ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.treePath_isPath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The chosen walk satisfies the path predicate from the unique path property.

**Theorem 1.3 (Moving toward a vertex across the cut).**

$$\forall ( V : \operatorname{Type} ) , [ \operatorname{DecidableEq} ( V ) ] \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( h : \operatorname{IsTree} ( G ) ) , \forall ( u v x : V ) , \operatorname{Adj} ( G , u , v ) \land v \in \operatorname{support} ( \operatorname{treePath} ( h , u , x ) ) \implies \operatorname{dist} ( G , u , x ) = \operatorname{dist} ( G , v , x ) + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.edge_distance_of_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the neighbor occurs on the path to the destination, traversing the edge reduces the remaining distance by one.

**Theorem 1.4 (Moving away from a vertex across the cut).**

$$\forall ( V : \operatorname{Type} ) , \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( h : \operatorname{IsTree} ( G ) ) , \forall ( u v x : V ) , \operatorname{Adj} ( G , u , v ) \land v \neg   \in \operatorname{support} ( \operatorname{treePath} ( h , u , x ) ) \implies \operatorname{dist} ( G , v , x ) = \operatorname{dist} ( G , u , x ) + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.edge_distance_of_notMem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the neighbor is absent from the path to the destination, traversing the edge increases the remaining distance by one.

**Definition 1.5 (Vertex transmission).**

$$\forall (V: \operatorname{Type}), [\operatorname{Fintype}\left(V\right)] \forall (G: \operatorname{SimpleGraph}\left(V\right)), \forall (v: V), \operatorname{transmission}\left(G, v\right) = \sum_{{x \in V}} \operatorname{dist}\left(G, v, x\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.transmission` (`✓ std3`).

*Citation.* Shunya Tamura; José Luis Palacios; Aleksandar Petojević (2026). *The Hitting Time Asymmetry Index of Graphs*. DOI: [10.48550/arXiv.2612.03860](https://doi.org/10.48550/arXiv.2612.03860). URL: <https://arxiv.org/abs/2612.03860v1>.

*Commentary.*

Sum the shortest-path distances to all vertices, including distance zero at the starting vertex.

**Definition 1.6 (Vertices beyond the oriented cut).**

$$\forall ( V : \operatorname{Type} ) , [ \operatorname{DecidableEq} ( V ) ] [ \operatorname{Fintype} ( V ) ] \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( h : \operatorname{IsTree} ( G ) ) , \forall ( u v x : V ) , x \in \operatorname{childSide} ( h , u , v ) \Leftrightarrow v \in \operatorname{support} ( \operatorname{treePath} ( h , u , x ) )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.childSide` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This finite set contains the destinations whose path from the first endpoint includes the second endpoint.

**Theorem 1.7 (Transmission difference across an edge).**

$$\forall ( V : \operatorname{Type} ) , [ \operatorname{DecidableEq} ( V ) ] [ \operatorname{Fintype} ( V ) ] \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( h : \operatorname{IsTree} ( G ) ) , \forall ( u v : V ) , \operatorname{Adj} ( G , u , v ) \implies \operatorname{transmission} ( G , v ) - \operatorname{transmission} ( G , u ) = \operatorname{card} ( V ) - 2 \cdot \operatorname{card} ( \operatorname{childSide} ( h , u , v ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.transmission_edge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The change in transmission is the tree order minus twice the number of vertices on the destination side.

**Theorem 1.8 (Two-tail threshold bound).**

$$\forall ( V : \operatorname{Type} ) , [ \operatorname{Fintype} ( V ) ] \forall ( h : V \Rightarrow \mathbb {Q} ) , \forall ( A B : \operatorname{Finset} ( V ) ) , \forall ( k : \mathbb {N} ) , \forall ( \alpha \beta : \mathbb {Q} ) , \operatorname{card} ( A ) = k \land \operatorname{card} ( B ) = k \implies \sum_{{v \in A}} h ( v ) - \sum_{{v \in B}} h ( v ) \leq k \cdot \beta + ( \operatorname{card} ( V ) - k ) \cdot \alpha - \sum_{{v \in V}} ( \operatorname{min} ( h ( v ) , \alpha ) - \operatorname{max} ( 0 , h ( v ) - \beta ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.spread_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference of any two equal-cardinality sums is bounded by the two thresholds and the full sum of capped heights minus upper excesses.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.childSide`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.edge_distance_of_mem`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.edge_distance_of_notMem`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.spread_threshold`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.transmission`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.transmission_edge`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.treePath`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/TreeTransmission.treePath_isPath`
