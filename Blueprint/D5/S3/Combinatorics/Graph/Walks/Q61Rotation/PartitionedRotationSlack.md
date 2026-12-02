# Integrated slack for a partitioned rotation

## Abstract

Integrated Bellman slack and endpoint mismatch bounds for partitioned rotations.

A positive duration and center gain are constant within each cell. Two blocks of cells cover the lifted rotation interval. https://github.com/the-omega-institute/trureturing-source-theories/pull/65

**Theorem 1.1 (Uncut min-plus steps induce cell slack).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.nonnegativeSlack_of_subsolution`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.nonnegativeSlack_of_subsolution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A cell label supplies the duration and center gain. A lifted point in its zero-penalty guard with the specified translated successor converts the physical Bellman subsolution into nonnegative cell slack.

**Theorem 1.2 (The translated potential terms cancel).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.sum_integral_slack`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.sum_integral_slack` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two translations partition the same interval on the source and target sides. The net slack is the rate gap times the positive total duration mass.

**Theorem 1.3 (The weighted rotation rate is a lower bound).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.rotationRate_le`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.rotationRate_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every cell has nonnegative Bellman slack, the candidate coefficient is at least the total gain mass divided by the total duration mass.

**Theorem 1.4 (Equality forces both integrated slacks to vanish).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.totalSlacks_eq_zero_at_rotationRate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.totalSlacks_eq_zero_at_rotationRate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the weighted rotation rate both blocks separately have zero integrated slack.

**Theorem 1.5 (Adjacent centered gains agree at equality).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.adjacent_centered_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.adjacent_centered_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Continuity and vanishing integrated slack force pointwise equality on each closed cell, including its shared boundary with an adjacent cell.

**Theorem 1.6 (A mismatch at a cut forces positive slack area).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.cut_mismatch_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.cut_mismatch_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A half-Lipschitz potential makes each slack function one-Lipschitz. The cell with larger endpoint slack pays an area lower bound controlled by the gap and that cell's width.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.adjacent_centered_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.cut_mismatch_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.nonnegativeSlack_of_subsolution`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.rotationRate_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.sum_integral_slack`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Rotation/PartitionedRotationSlack.totalSlacks_eq_zero_at_rotationRate`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61CriticalPotential](../Q61CriticalPotential.md)
