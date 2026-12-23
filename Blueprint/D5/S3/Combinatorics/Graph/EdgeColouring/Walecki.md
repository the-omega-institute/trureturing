# Walecki row cycles and their antipodal matching

## Abstract

Walecki cycles partition the complete graph on an odd row set. Their middle transitions form an antipodal perfect matching on the finite rows.

**Definition 1.1 (Cycle order).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowCycle`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowCycle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* M. A. Ollis and D. T. Willmott (2011). *On twizzler, zigzag and graceful terraces*. URL: <https://ajc.maths.uq.edu.au/pdf/51/ajc_v51_p243.pdf>.

*Commentary.*

For a positive n the rows are a distinguished row and the residues modulo 2n. Each cycle is indexed by an integer i from 0 through n−1. After the distinguished row, the cycle visits the translates by i of 0, −1, 1, −2, …, −n, each exactly once.

**Theorem 1.2 (Distinguished row).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowCycle_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowCycle_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Position zero is the distinguished row in every cycle.

**Definition 1.3 (Cycle transitions).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge`

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An edge joins a position to its cyclic successor. The last position joins back to zero.

**Theorem 1.4 (Exact coverage of unordered edges).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge_existsUnique`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge_existsUnique` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every complete-graph edge occurs at exactly one cycle index and position. Finite endpoints have sum 2i or 2i−1 modulo 2n. For an edge at the distinguished row, the other endpoint is congruent to i modulo n. These symmetric rules recover the cycle index. A fixed cycle has no repeated unordered transition, and the number of positions equals the number of edges.

**Theorem 1.5 (Edges in the matching).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.mem_antipodalMatching_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.mem_antipodalMatching_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The matching edges are exactly the unordered pairs of a finite residue and its translate by n.

**Theorem 1.6 (Matching with one distinguished row).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.antipodalMatching_isMatching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.antipodalMatching_isMatching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every row in the support has exactly one matching neighbor. The support is the set of finite rows.

**Theorem 1.7 (Perfect matching on the finite rows).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.antipodalMatching_isPerfectMatching`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.antipodalMatching_isPerfectMatching` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation by n modulo 2n is a fixed-point-free involution, so the graph on the finite rows is a perfect matching.

**Theorem 1.8 (Unique selected transition).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge_mem_antipodalMatching_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge_mem_antipodalMatching_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The transition at position n is the only matching edge in each cycle. At an interior position p the absolute difference of the untranslated representatives is 2n−p.

**Theorem 1.9 (Endpoints of the selected edge).**

Lean statement: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.selectedRowEdge`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.selectedRowEdge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In cycle i the chosen unordered pair consists of i plus the integer part of n/2 and its translate by n modulo 2n. These are the row pairs used by cut-coloring.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.antipodalMatching_isMatching`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.antipodalMatching_isPerfectMatching`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.mem_antipodalMatching_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowCycle`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowCycle_zero`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge_existsUnique`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.rowEdge_mem_antipodalMatching_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeColouring/Walecki.selectedRowEdge`
