# Mojallal’s Question 6.2 with bounded degree

## Abstract

The forcing–packing gap is unbounded on connected graphs of degree at most fifteen with equal ordinary and fractional zero forcing.

**Definition 1.1 (Fourteen vertices per gadget).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.Vertex`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Each index carries the eleven-vertex seed, an apex and two private leaves.

**Definition 1.2 (Path of connectors).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.connectorPath`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.connectorPath` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Two indices are adjacent exactly when their natural-number labels are consecutive.

**Definition 1.3 (The graph family).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph`

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

At each index put the seed from Figure 2, join its eleven vertices to the apex and attach two private leaves there. Use the connector path to join the apices.

**Theorem 1.4 (Exact packing and forcing values).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_values`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_values` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Corollary 4.6 gives the seed packing number one and both seed forcing numbers two. The family proof verifies those seed values using an exhaustive containment check over the eleven-bit masks, a two-vertex transversal and four half-weight fort inequalities. The apex and leaf pair increase each parameter by one. Disjoint copies multiply the gadget values by the number of indices, as in Lemma 2.2. The private-leaf argument shows that adding the path between the apices preserves all three values.

**Theorem 1.5 (Connectedness for positive size).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_connected`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_connected` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

When the number of indices is positive, every apex is reachable along the path from index zero. Every other vertex is adjacent to its own apex.

**Theorem 1.6 (Degree at most fifteen).**

Lean statement: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_degree_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_degree_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

A vertex has at most thirteen neighbors within its gadget and at most two neighboring apices on the path.

**Theorem 1.7 (Unbounded gap with a fixed degree bound).**

$$\forall B \in \mathbb{R},\; \exists V \in Type,\; \exists f \in \operatorname{Fintype}\left(V\right),\; \exists d \in \operatorname{DecidableEq}\left(V\right),\; \exists G \in \operatorname{SimpleGraph}\left(V\right),\; \exists a \in \operatorname{DecidableRel}\left(\operatorname{Adj}\left(G\right)\right),\; \operatorname{Connected}\left(G\right) \land \left((\forall x \in V,\; \operatorname{degree}\left(G, x\right) \le 15) \land \left(\operatorname{Zstar}\left(G, f, d, a\right) = (\operatorname{Z}\left(G\right) : \mathbb{R}) \land B < (\operatorname{Z}\left(G\right) : \mathbb{R}) - (\operatorname{ft}\left(G, f, d, a\right) : \mathbb{R})\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking` (`✓ std3`). ∎

*Resolves.* `Problems/mojallal-2026-q62-connected-zero-forcing-gap` (proved) by `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mojallal-2026-q62-connected-zero-forcing-gap","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

For a real bound B, choose a natural n greater than B and take k equal to n plus one. The same finite simple graph supplies connectedness, the degree bound, equality of fractional and ordinary zero forcing, and a strict real gap of k. The witnesses f, d and a supply finiteness, decidable vertex equality and decidable adjacency. A minimum ordinary fort transversal also yields a fractional cover attaining the common value by taking its indicator. Theorem 5.2 treats disconnected unions, and Question 6.2 asks about connected graphs.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.connectorPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_connected`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_degree_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.graph_values`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/MojallalBoundedDegreeGap.unbounded_connected_degree_le_fifteen_zeroForcing_sub_fortPacking`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/ApexConnections](../Forts/ApexConnections.md)
- Dependency: [D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters](../Forts/DisjointCopyParameters.md)
