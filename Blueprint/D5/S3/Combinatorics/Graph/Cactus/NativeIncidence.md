# The cactus incidence tree

## Abstract

The incidence graph uses the original vertices and the actual cycle and bridge blocks. Counting the edges outside a spanning tree gives the tree property for this incidence graph and the decomposition of the ambient order.

**Definition 1.1 (Ambient bridges).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.bridges`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.bridges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An element is an actual edge of the ambient graph whose deletion disconnects its endpoints.

**Definition 1.2 (Native blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.Block`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.Block` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The block type is the disjoint sum of cycle edge sets and ambient bridges.

**Definition 1.3 (Edges of a native block).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockEdges`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the cycle edge set or the singleton bridge edge according to the block kind.

**Definition 1.4 (Vertices of a native block).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockVerts`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockVerts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The vertices of a block are the endpoints of its edges.

**Definition 1.5 (Vertex-block incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The incidence graph has ambient vertices on one side and native blocks on the other. An edge records that the vertex is an endpoint of an edge of the block.

**Theorem 1.6 (Ambient edge inclusion).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockEdges_subset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockEdges_subset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every edge of a block is an edge of the original graph.

**Theorem 1.7 (The native edge partition).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.existsUnique_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.existsUnique_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every ambient edge lies in a unique native block of an edge-set cactus. A nonbridge lies in a cycle, and two different cycles cannot share that edge.

**Theorem 1.8 (One omitted edge per cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.existsUnique_outside`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.existsUnique_outside` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A spanning tree of a cactus omits exactly one edge of each simple cycle. Each omitted edge determines a fundamental cycle using its spanning-tree path.

**Theorem 1.9 (Ambient edges and cycles).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.edge_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.edge_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a connected edge-set cactus on a finite vertex type V. The number of ambient edges plus one equals the number of vertices plus the number of cycle edge sets.

**Theorem 1.10 (Connectivity of incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The vertex–block incidence graph of a connected edge-set cactus G is connected. Each ambient edge gives a two-step incidence walk through its block, and every block reaches an ambient endpoint.

**Theorem 1.11 (Vertices of a cycle block).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.card_cycle_block`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.card_cycle_block` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A simple cycle has equally many distinct vertices and edges, so the block vertex count equals its edge-set cardinality.

**Theorem 1.12 (The native incidence tree).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence_isTree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence_isTree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A connected finite edge-set cactus has a tree as its vertex-block incidence graph. Its edges count the incidences contributed by all native blocks.

**Theorem 1.13 (Ambient order from block sizes).**

$$n = 1 + e + d \cdot (k - 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.vertex_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a connected edge-set cactus on a finite vertex type V. Suppose k ≥ 1 and every cycle edge set of G has cardinality k. Write n for the cardinality of V, e for the number of bridges, and d for the number of cycle edge sets. The term d(k−1) counts the contribution from the cycles.

**Theorem 1.14 (Induced edges of a block).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_induced`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_induced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a native block in a connected finite cactus, the ambient edges with both endpoints in its vertex set are exactly its own edges.

**Theorem 1.15 (Edges of a standard cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.cycle_edge_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.cycle_edge_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cycle on m+3 vertices has m+3 edges. The degree sum counts each edge twice.

**Theorem 1.16 (The graph of a cycle block).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.cycle_block_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.cycle_block_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A native cycle block induces a graph isomorphic to the standard cycle with order equal to the block edge-set cardinality.

**Theorem 1.17 (The graph of a bridge block).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.bridge_block_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.bridge_block_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two endpoints of a bridge induce the complete graph on two vertices.

**Theorem 1.18 (Connected native blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every native block of a connected finite cactus induces a connected graph.

**Definition 1.19 (Deleting one incidence edge).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.sever`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.sever` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Delete the incidence edge linking the specified ambient vertex to the specified block.

**Definition 1.20 (The trunk after an incidence cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.trunk`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.trunk` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the ambient vertices reachable from the specified ambient vertex after deleting the incidence edge.

**Definition 1.21 (The branch after an incidence cut).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.branch`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.branch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the ambient vertices reachable from the block after deleting the incidence edge, and include the cut vertex.

**Theorem 1.22 (The native cut covers the carrier).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.trunk_union_branch`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.trunk_union_branch` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a connected edge-set cactus G, any ambient vertex r and any block B, trunk G r B and branch G r B together cover the entire ambient vertex type.

**Theorem 1.23 (Native one-vertex separation).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.native_oneCut`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.native_oneCut` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a connected edge-set cactus on a finite vertex type, and let r be incident to a block B. Then OneCut G r (trunk G r B) (branch G r B) holds. The sides meet exactly at r, with no edge between their exclusive sides.

**Theorem 1.24 (Both native pieces are connected).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.native_cut_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.native_cut_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let G be a connected edge-set cactus on a finite vertex type, and let r be incident to a block B. Both induced graphs on trunk G r B and branch G r B are connected.

**Theorem 1.25 (Which side contains each incident block).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_side`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_side` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a graph G, ambient vertex r and block B, the vertices of B lie in branch G r B. For any block C distinct from B with r incident to C, the vertices of C lie in trunk G r B.

**Definition 1.26 (Common cycle length).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.Uniform`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.Uniform` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each native cycle edge set has cardinality k. An empty cycle family satisfies this condition for any k.

**Theorem 1.27 (Uniformity through the length counts).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.uniform_iff_cycle_counts`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.uniform_iff_cycle_counts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite vertex type, common cycle length k is equivalent to vanishing counts at every length distinct from k.

**Theorem 1.28 (The cycle family at the common length).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.uniform_cycles`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.uniform_cycles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under uniformity the length-k cycle edge sets exhaust the cycle family.

**Definition 1.29 (The finite extremal class).**

Lean statement: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.HasParameters`

*Formalization.* `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.HasParameters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The graph is connected and is an edge-set cactus, each cycle has length k, and the family of cycle edge sets has cardinality d. Finiteness of the carrier is supplied by the extremal theorems.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.Block`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.HasParameters`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.Uniform`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockEdges_subset`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.blockVerts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_induced`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.block_side`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.branch`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.bridge_block_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.bridges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.card_cycle_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.cycle_block_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.cycle_edge_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.edge_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.existsUnique_block`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.existsUnique_outside`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.incidence_isTree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.native_cut_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.native_oneCut`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.sever`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.trunk`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.trunk_union_branch`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.uniform_cycles`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.uniform_iff_cycle_counts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Cactus/NativeIncidence.vertex_count`
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/CycleEdgeFamilies](CycleEdgeFamilies.md)
- Dependency: [D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments](MarkedAttachments.md)
