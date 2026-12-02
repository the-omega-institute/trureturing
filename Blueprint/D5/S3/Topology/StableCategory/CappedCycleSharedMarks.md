# Shared caps of capped cycles

## Abstract

Categorical partitions across shared caps of capped cycles

**Definition 1.1 (The enlarged core includes every cap with a supported tip edge).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.sharedCore`

*Formalization.* `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.sharedCore` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Take the union of the cycle core and the full simplex of each cap whose tip edge lies in the support.

**Definition 1.2 (The seam lies in the old complex).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.Seam`

*Formalization.* `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.Seam` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Every nonempty face of the enlarged core supported on the overlap maps into the old complex under the block embedding.

**Theorem 1.3 (Compatible shared caps allow both colours to extend).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.extend_over_capped_cycle`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.extend_over_capped_cycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Embed a capped cycle of length at least six and divisible by three in an ambient complex whose nonempty faces are connected by comparisons. Require that the shared vertices come from the support, that the old complex contains the seam, and that a centre in the support belongs to every cap with a supported tip edge. The enlarged core is a cone at this centre, every augmented trace belongs to the seam, and the remaining marks are private. Starting with a categorical lower blue class of old faces containing all old singletons and a categorical old red complement, the trace extension gives a lower blue class in the union and two categorical classes with exact old restrictions. Every singleton in the union is blue.

**Theorem 1.4 (Every full tetrahedral gate allows both colours to extend).**

Lean statement: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.extend_over_tetrahedral_gate`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.extend_over_tetrahedral_gate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Trureturing contributors (2026). *Relative colourings of triangle-free dual blocks*. URL: <https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026trianglefreedualblocks.md>.

*Commentary.*

Take a tetrahedral face whose image lies in the old complex, with all off-gate vertices fresh. A centre in the gate lies in every included cap because a tip edge confines its cofaces to its cap. The old tetrahedron contains the seam. Under the same cycle, ambient connectivity and old partition assumptions, this centre gives the lower blue class and both categorical classes in the union, with exact old restrictions and every singleton blue.

## References

- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.Seam`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.extend_over_capped_cycle`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.extend_over_tetrahedral_gate`
- Truth anchor: `D5/S3/Topology/StableCategory/CappedCycleSharedMarks.sharedCore`
- Dependency: [D5/S3/Topology/StableCategory/CappedConicalTrace](CappedConicalTrace.md)
- Dependency: [D5/S3/Topology/StableCategory/CappedCycleTree](CappedCycleTree.md)
