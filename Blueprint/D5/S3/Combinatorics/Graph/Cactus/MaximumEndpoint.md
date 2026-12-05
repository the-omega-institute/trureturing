# Sharp maximum with equality and attainment

## Abstract

For order n and d cycles of common length k at least three, the bridge count is e=n-1-d(k-1). The sharp maximum is attained by identifying one vertex of each cycle and each bridge to a common root. This gives the maximum direction of arXiv:2612.02504v1, Section 5.3(3).

**Definition 1.1 (Indices of the bundle pieces).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.Index`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.Index` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index the d cycles and e edges by the disjoint sum of their two finite index types.

**Definition 1.2 (Order of a bundle piece).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.size`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.size` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cycle index types have size m+3. Edge index types have size two.

**Definition 1.3 (The chosen piece root).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.zero`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.zero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The point with coordinate zero is the vertex identified with the common bundle root.

**Definition 1.4 (A cycle or bridge piece).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.piece`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.piece` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each cycle index carries a standard cycle of order m+3. Each bridge index carries the complete graph on two vertices.

**Definition 1.5 (The canonical bundle carrier).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.Carrier`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.Carrier` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The carrier has one common root and the disjoint sum of the nonroot vertices of the indexed pieces.

**Definition 1.6 (Embedding an indexed piece).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.embed`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.embed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Map its chosen root to the common root and label each other vertex by its piece index and its original coordinate.

**Definition 1.7 (The canonical bundle graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Include the edges of each indexed piece under its embedding into the common carrier. An empty collection of pieces gives a singleton graph.

**Theorem 1.8 (Every centered cactus is the canonical bundle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.canonical_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.canonical_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a correspondence between the cycle blocks and between the bridges. Rotate each cycle or swap each bridge to match the root and combine the resulting maps on the disjoint noncentral vertices.

**Theorem 1.9 (Equality as a graph isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.maximum_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.maximum_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The maximum for the prescribed bridge and cycle counts is attained exactly by graphs isomorphic to the bundle with those parameters.

**Theorem 1.10 (Connectivity of the canonical bundle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every piece is connected through the common root, so every vertex reaches it.

**Theorem 1.11 (Parameters of the canonical bundle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_parameters`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_parameters` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bundle is a connected edge-set cactus with exactly d cycles, each of length m+3. Each simple cycle stays within a single piece.

**Theorem 1.12 (Order of the canonical bundle).**

$$\operatorname{order}\left(\operatorname{bundle}\left(m, d, e\right)\right) = 1 + e + d \cdot (m + 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Count one shared vertex and all the remaining vertices of each piece. The order is 1+e+d(m+2).

**Theorem 1.13 (Parameters under relabeling).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.parameters_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.parameters_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Graph isomorphism preserves connectivity, the edge-set cactus property, uniformity, and the number of cycles.

**Theorem 1.14 (The sharp maximum and all equality cases).**

$$(\operatorname{total}\left(G\right) \le \operatorname{maximumValue}\left(k, d, e\right)) \land (\operatorname{total}\left(G\right) = \operatorname{maximumValue}\left(k, d, e\right) \Leftrightarrow \operatorname{Iso}\left(\operatorname{bundle}\left(k - 3, d, e\right), G\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.first_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For n vertices and d cycles of common length k at least three, the total is at most the value with e=n-1-d(k-1). Equality is equivalent to isomorphism with the canonical bundle of d cycles and e bridges. The count of each vertex set is independent of how many spanning subgraphs it contains.

**Theorem 1.15 (Attainment for every feasible order).**

$$\exists H : \operatorname{SimpleGraph}\left(\operatorname{Fin}\left(n\right)\right), \operatorname{HasParameters}\left(H, k, d\right) \land (\operatorname{total}\left(H\right) = \operatorname{maximumValue}\left(k, d, e\right)) \land \operatorname{Iso}\left(\operatorname{bundle}\left(k - 3, d, e\right), H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.attains_first_maximum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If k is at least three and n is at least 1+d(k-1), transport the canonical bundle to Fin n. The transported graph has the prescribed parameters, attains the stated value, and is isomorphic to the bundle.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.Carrier`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.Index`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.attains_first_maximum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.bundle_parameters`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.canonical_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.embed`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.first_maximum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.maximum_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.parameters_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.piece`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.size`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/MaximumEndpoint.zero`
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/BundleMaximum](BundleMaximum.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies](CycleEdgeFamilies.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments](MarkedAttachments.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/NativeIncidence](NativeIncidence.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/Reattachment](Reattachment.md)
