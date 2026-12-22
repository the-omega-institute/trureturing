# Selected-row cuts of the residual cycles

## Abstract

A matching between the selected rows determines which edges to cut in the residual cycles.

**Definition 1.1 (The quarter column).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.quarterColumn`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.quarterColumn` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At odd column order, multiplication by two is invertible. Applying its inverse twice to one gives the quarter column.

**Definition 1.2 (The half offset).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.halfOffset`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.halfOffset` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At odd column order at least five, twice the quarter column is a residual offset because it differs from zero and one.

**Definition 1.3 (Target column).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutTarget`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Negate the source column and exchange the targets at source columns zero and minus one half.

**Definition 1.4 (Cuts on the selected pair of rows).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matching joins each source column to its prescribed target across the selected antipodal transition.

**Theorem 1.5 (Exact matching coverage).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_coverage`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_coverage` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vertex has a unique matching neighbor exactly when it lies on one of the two selected rows.

**Definition 1.6 (Native cut edge).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutEdge`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The unordered cut edge is specified by its column on the source row.

**Theorem 1.7 (Matching edge membership).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_mem_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_mem_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The edge set of the matching consists exactly of the native cut edges.

**Theorem 1.8 (Distinct columns give distinct edges).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutEdge_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutEdge_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source and target rows are distinct, so the native edge recovers the source column.

**Theorem 1.9 (Disjointness from the base).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_disjoint_base`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_disjoint_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every cut has a residual label because its offset differs from one.

**Theorem 1.10 (Exact residual intersections).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_residual_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_residual_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A cut belongs only to residual factors of its own row cycle. An ordinary offset d gives the unique source column minus d over two. The half offset gives sources minus one half, minus one quarter and zero.

**Theorem 1.11 (Three distinct cuts at the half offset).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cutEdges_distinct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cutEdges_distinct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three exceptional source columns give pairwise distinct native edges.

**Theorem 1.12 (One cut in each ordinary residual cycle).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.ordinary_cut_existsUnique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.ordinary_cut_existsUnique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each residual factor of a cycle at an offset other than one half meets that cycle's selected matching in exactly one edge.

**Theorem 1.13 (Cut membership in lap coordinates).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_lap_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_lap_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A residual lap edge is cut precisely at row position zero when its source column is among the cuts for its offset.

**Theorem 1.14 (Exceptional laps).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cut_lap_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cut_lap_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The half-offset displacement is one quarter per lap. At the selected transition, the cuts occur on laps minus two, minus one and zero.

**Theorem 1.15 (Exceptional cyclic indices).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cut_cycle_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cut_cycle_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If n is the column order and m is the row order, the three source indices in the cyclic order based at column zero are (n−2)m, (n−1)m and zero.

**Theorem 1.16 (Even lengths after cutting).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cut_segment_parities`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cut_segment_parities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One cut leaves nm−1 edges. Starting at the minus-half cut, the two short segments each have m−1 edges and the wrapping segment has (n−2)m−1 edges. All four lengths are even for odd m and n.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutEdge`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutEdge_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_coverage`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_disjoint_base`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_lap_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_mem_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutMatching_residual_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cutTarget`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.cut_segment_parities`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.halfOffset`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cutEdges_distinct`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cut_cycle_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.half_cut_lap_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.ordinary_cut_existsUnique`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/SelectedRowCuts.quarterColumn`
- Dependency: [D5/S3/Combinatorics/Graph/EdgeColouring/OddDirectProductFactors](OddDirectProductFactors.md)
