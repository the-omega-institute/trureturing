# Physical rows and seam relabeling

## Abstract

A columnwise color change identifies the physical circular and Möbius seams with the bipartition-labeled graph and carries literal cut faces across the relabeling.

**Definition 1.1 (Allowed seam parity).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.Allowed`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.Allowed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The circular seam requires even n. The Möbius seam requires odd n.

**Definition 1.2 (Physical ladder graph).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.rowGraph`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.rowGraph` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A rung exchanges rows in one column. Successive columns are joined along the same row except at the Möbius seam, which exchanges rows across the wrap.

**Definition 1.3 (Graph isomorphism for both allowed seams).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.rowGraphIso`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.rowGraphIso` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the color as the physical row in even columns and flip it in odd columns. This involution preserves the rung rule. The parity condition makes the color flip along the last rail edge give exactly the physical seam rule.

**Theorem 1.4 (Relabeling preserves literal cut faces).**

$$\forall n \in Nat,\; \forall G \in \operatorname{SimpleGraph}\left(\operatorname{Vertex}\left(n\right)\right),\; \forall H \in \operatorname{SimpleGraph}\left(\operatorname{Vertex}\left(n\right)\right),\; \forall e \in \operatorname{GraphIso}\left(G, H\right),\; \forall s \in \operatorname{Finset}\left(\operatorname{Vertex}\left(n\right)\right),\; \operatorname{mem}\left(\operatorname{map}\left(\operatorname{embedding}\left(e\right), s\right), \operatorname{tripleCut}\left(H\right)\right) \Leftrightarrow \operatorname{mem}\left(s, \operatorname{tripleCut}\left(G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.map_mem_tripleCut_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A graph isomorphism maps each deleted triple bijectively to a deleted triple, and its restriction is an isomorphism of the induced survivor graphs. The inverse preserves the same disconnectedness and inclusion conditions.

**Definition 1.5 (Cut complex in the paper's row labels).**

Lean statement: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.sourceCut`

*Formalization.* `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.sourceCut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At n ≥ 5 this is the literal deletion complex of the physical row graph. The graph isomorphism uses the additional seam parity condition.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.Allowed`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.map_mem_tripleCut_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.rowGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.rowGraphIso`
- Truth anchor: `D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadderRows.sourceCut`
- Dependency: [D5/S3/Combinatorics/Graph/LadderCut/BipartiteLadder](BipartiteLadder.md)
