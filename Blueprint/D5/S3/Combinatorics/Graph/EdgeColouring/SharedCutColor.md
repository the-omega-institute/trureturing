# The shared cut color

## Abstract

All the selected product matchings together form one matching on the finite rows.

**Definition 1.1 (The shared matching).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the union of the native cut matchings over the Walecki row cycles.

**Theorem 1.2 (Exact shared color incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_coverage`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_coverage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vertex off the unmatched row has exactly one incident cut edge. A vertex on the unmatched row has none.

**Theorem 1.3 (Shared cuts avoid the base).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_disjoint_base`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_disjoint_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every edge of the shared matching lies outside the base factor.

**Theorem 1.4 (Shared cuts in a residual factor).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_residual_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_residual_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A residual edge is in the shared matching exactly when it belongs to the cut matching of its own row cycle.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_coverage`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_disjoint_base`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SharedCutColor.sharedCuts_residual_iff`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts](SelectedRowCuts.md)
