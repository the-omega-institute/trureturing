# Connecting a graph with an apex and two leaves

## Abstract

An apex and two leaves increase fort packing and both forcing numbers by one when the old graph has no isolated vertices.

**Definition 1.1 (Vertices of the extension).**

$$\forall V \in Type,\; \operatorname{Vertex}\left(V\right) = \operatorname{Option}\left(\operatorname{Sum}\left(V, Bool\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The option's none value is the apex. A present value is either an old vertex or one of two Boolean labels for the new leaves.

**Definition 1.2 (Embedding of old vertices).**

$$\forall V \in Type,\; \forall x \in V,\; \operatorname{old}\left(x\right) = \operatorname{some}\left(\operatorname{inl}\left(x\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.old` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The embedding preserves the old vertex label.

**Definition 1.3 (Leaf labels).**

$$\forall V \in Type,\; \forall b \in Bool,\; \operatorname{leaf}\left(V, b\right) = \operatorname{some}\left(\operatorname{inr}\left(b\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.leaf` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each Boolean selects one new leaf.

**Definition 1.4 (The two leaves).**

$$\forall V \in Type,\; [\operatorname{DecidableEq}\left(V\right)] \operatorname{leafPair}\left(V\right) = \{\operatorname{leaf}\left(V, false\right), \operatorname{leaf}\left(V, true\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.leafPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The pair consists of the leaves labeled false and true.

**Definition 1.5 (The extended graph).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; \operatorname{graph}\left(G\right) = \operatorname{comap}\left(\operatorname{universalJoin}\left(\operatorname{disjointSum}\left(G, \operatorname{emptyGraph}\left(Bool\right)\right)\right), \operatorname{optionEquivSumPUnit}\left(\operatorname{Vertex}\left(V\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.graph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the disjoint sum of the old graph and two isolated vertices and join it to a one-vertex graph. Transport adjacency to the option type. All old edges are preserved and the two leaf edges meet only at the new apex.

**Definition 1.6 (Decidable adjacency).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \operatorname{DecidableRel}\left(\operatorname{Adj}\left(\operatorname{graph}\left(G\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.instDecidableRelVertexAdjGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Case analysis on the option and sum constructors decides adjacency from the old adjacency decision and the new edges.

**Theorem 1.7 (The leaf pair is a fort).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \operatorname{IsFort}\left(\operatorname{graph}\left(G\right), \operatorname{leafPair}\left(V\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.leafPair_isFort` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The apex sees two selected neighbors and every other outside vertex sees zero.

**Theorem 1.8 (Every old fort vertex has a second vertex).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \left(\forall x \in V,\; \exists y \in V,\; \operatorname{Adj}\left(G, x, y\right)\right) \Rightarrow \left(\forall T \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, T\right) \Rightarrow \left(\forall x \in V,\; x \in T \Rightarrow \left(\exists y \in V,\; y \in T \land y \ne x\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.not_isFort_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the fort were a singleton, a neighbor of its sole member would see exactly one fort vertex. The no-isolates hypothesis gives that neighbor.

**Theorem 1.9 (Old forts remain forts).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \left(\forall x \in V,\; \exists y \in V,\; \operatorname{Adj}\left(G, x, y\right)\right) \Rightarrow \left(\forall T \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, T\right) \Rightarrow \operatorname{IsFort}\left(\operatorname{graph}\left(G\right), \operatorname{map}\left(\operatorname{old}\left(V\right), T\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.map_old_isFort` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An old fort has at least two vertices, so its image passes the apex condition. Old outside vertices preserve their selected neighbors, and the new leaves have none.

**Theorem 1.10 (Every extended fort contains one of the two kinds).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \forall F \in \operatorname{Finset}\left(\operatorname{Vertex}\left(V\right)\right),\; \operatorname{IsFort}\left(\operatorname{graph}\left(G\right), F\right) \Rightarrow \left(\operatorname{leafPair}\left(V\right) \subseteq F \lor \left(\exists T \in \operatorname{Finset}\left(V\right),\; \operatorname{IsFort}\left(G, T\right) \land \operatorname{map}\left(\operatorname{old}\left(V\right), T\right) \subseteq F\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.fort_contains_leafPair_or_old` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A fort containing the apex contains both leaves. If it omits the apex, any nonempty restriction to old vertices is an old fort. A fort made from leaves alone must contain both. This direction applies to every old graph.

**Theorem 1.11 (Fort packing increases by one).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \left(\forall x \in V,\; \exists y \in V,\; \operatorname{Adj}\left(G, x, y\right)\right) \Rightarrow \operatorname{ft}\left(\operatorname{graph}\left(G\right)\right) = \operatorname{ft}\left(G\right) + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.fortPackingNumber_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A maximum old packing and the leaf pair form an extended packing. Conversely, at most one packed fort contains both leaves, and the rest can be restricted to disjoint old forts.

**Theorem 1.12 (Ordinary zero forcing increases by one).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \left(\forall x \in V,\; \exists y \in V,\; \operatorname{Adj}\left(G, x, y\right)\right) \Rightarrow \operatorname{Z}\left(\operatorname{graph}\left(G\right)\right) = \operatorname{Z}\left(G\right) + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.zeroForcingNumber_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A transversal restricts to an old transversal and must meet the leaf pair. Extending an old transversal by one leaf meets all extended forts.

**Theorem 1.13 (Fractional zero forcing increases by one).**

$$\forall V \in Type,\; \forall G \in \operatorname{SimpleGraph}\left(V\right),\; [\operatorname{Fintype}\left(V\right)] [\operatorname{DecidableEq}\left(V\right)] [\operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right)] \left(\forall x \in V,\; \exists y \in V,\; \operatorname{Adj}\left(G, x, y\right)\right) \Rightarrow \operatorname{Zstar}\left(\operatorname{graph}\left(G\right)\right) = \operatorname{Zstar}\left(G\right) + 1$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.fractionalZeroForcingNumber_graph` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Restrict a cover to old vertices and use the leaf-pair constraint to charge at least one extra unit. Take an optimal old cover from fractionalZeroForcing_attained and extend it by placing weight one on a leaf and zero on the apex and other leaf.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.fortPackingNumber_graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.fort_contains_leafPair_or_old`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.fractionalZeroForcingNumber_graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.instDecidableRelVertexAdjGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.leaf`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.leafPair`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.leafPair_isFort`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.map_old_isFort`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.not_isFort_singleton`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.old`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/ApexTwoLeaves.zeroForcingNumber_graph`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/FortParameters](FortParameters.md)
- Dependency: [D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment](MojallalQuestion61LPAttainment.md)
- Dependency: [D5/S3/Combinatorics/Graph/PStability/Join](../PStability/Join.md)
