# Forts in disjoint copies

## Abstract

Forts embed into a chosen copy and every fort in a disjoint union contains one obtained this way.

**Definition 1.1 (Disjoint copies).**

$$\forall I \in Type,\; \forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{graph}\left(I, G\right) = \operatorname{boxProd}\left(\operatorname{emptyGraph}\left(I\right), G\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Cartesian product with the edgeless graph on the index type places one copy at each index.

**Definition 1.2 (Embedding into a copy).**

$$\forall I \in Type,\; \forall V \in Type,\; \forall i \in I,\; \forall x \in V,\; \operatorname{vertex}\left(i, x\right) = (i, x)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Attach the fixed index to each old vertex.

**Definition 1.3 (Decidable adjacency).**

$$\forall I \in Type,\; \forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableEq}\left(I\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \operatorname{DecidableRel}\left(\operatorname{Adj}\left(\operatorname{graph}\left(I, G\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.instDecidableRelProdAdjGraphOfDecidableEq` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Decide equality of indices and adjacency within the original graph.

**Theorem 1.4 (Adjacency within one copy).**

$$\forall I \in Type,\; \forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \forall x \in \operatorname{Prod}\left(I, V\right),\; \forall y \in \operatorname{Prod}\left(I, V\right),\; \operatorname{Adj}\left(\operatorname{graph}\left(I, G\right), x, y\right) \Leftrightarrow \left(\operatorname{Adj}\left(G, \operatorname{snd}\left(x\right), \operatorname{snd}\left(y\right)\right) \land \operatorname{fst}\left(x\right) = \operatorname{fst}\left(y\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.adj_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The graph on indices has no edges. Adjacency requires adjacent second coordinates and equal first coordinates.

**Theorem 1.5 (A fort embeds into one copy).**

$$\forall I \in Type,\; \forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall i \in I,\; \forall T \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, T\right) \Rightarrow \operatorname{IsFort}\left(\operatorname{graph}\left(I, G\right), \operatorname{map}\left(\operatorname{vertex}\left(i\right), T\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.map_isFort` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outside vertices in different copies see zero selected neighbors. Those in the chosen copy have their original selected-neighbor counts.

**Theorem 1.6 (Every fort contains a copy of an old fort).**

$$\forall I \in Type,\; \forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(I\right)] [\operatorname{DecidableEq}\left(I\right)] [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall F \in \operatorname{Finset}\left(\operatorname{Prod}\left(I, V\right)\right),\; \operatorname{IsFort}\left(\operatorname{graph}\left(I, G\right), F\right) \Rightarrow \left(\exists i \in I,\; \exists T \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, T\right) \land \operatorname{map}\left(\operatorname{vertex}\left(i\right), T\right) \subseteq F\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.fort_contains_copy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a copy that meets the fort. The nonempty restriction stays a fort because all neighbors of each vertex in that copy lie in the copy.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.adj_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.fort_contains_copy`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.instDecidableRelProdAdjGraphOfDecidableEq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.map_isFort`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/DisjointCopies.vertex`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/FortParameters](FortParameters.md)
