# Special graph partitions

## Abstract

Partition blocks with a common ambient distance bound

**Definition 1.1 (Bounded blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.BoundedBlock`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.BoundedBlock` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every pair in the block has extended distance at most d in the ambient graph. The witnessing walks may pass through vertices outside the block.

**Definition 1.2 (Equal bounded blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.GoodEqual`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.GoodEqual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every block of the finpartition has cardinality k and ambient extended distance at most d between any two of its vertices.

**Definition 1.3 (Special block sizes).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.SpecialSizes`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.SpecialSizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For zero remainder modulo k, every block has size k. For positive remainder, one block has the remainder size and every other block has size k.

**Definition 1.4 (Special graphs).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.IsSpecial`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.IsSpecial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For positive k and d, the whole finite vertex set admits a finpartition with the prescribed sizes and ambient distance bound.

**Theorem 1.5 (Part count from division).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.card_parts_eq_ceilDiv`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.card_parts_eq_ceilDiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive k, summing the prescribed sizes over the blocks yields the ceiling of the vertex count divided by k.

**Definition 1.6 (Forcing regions).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.ForcingRegion`

*Formalization.* `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.ForcingRegion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The tips lie inside the region, which lies inside the partitioned set. The region has k times as many vertices as tips. Distinct tips and every tip paired with an exterior vertex of the partitioned set have extended distance greater than d.

**Theorem 1.7 (Forcing regions are exhausted by tip blocks).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.forcingRegion_exhaustion`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.forcingRegion_exhaustion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each tip occupies a separate full block contained in the region. Their total cardinality exhausts the region, so every block lies inside it or is disjoint from it.

**Theorem 1.8 (Decomposition by forcing regions).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.forcingRegions_decompose`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.forcingRegions_decompose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For pairwise disjoint forcing regions, each full block lies in a unique region or in the complement of their union within the partitioned set. The restricted partitions satisfy GoodEqual and consist of the original blocks lying in their respective sets.

**Theorem 1.9 (Extension criterion for partitions).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.goodEqual_univ_iff_old`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.goodEqual_univ_iff_old` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume the forcing regions and the old set form a disjoint cover and each region has a supplied GoodEqual partition. Restriction gives a GoodEqual partition of the old set from one of the whole graph, and adjoining the local partitions gives the converse.

**Theorem 1.10 (Divisible order removes the remainder).**

Lean statement: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.isSpecial_iff_goodEqual_of_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.isSpecial_iff_goodEqual_of_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive k and d with k dividing the vertex count, a graph is special exactly when the full vertex set admits a GoodEqual partition.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.BoundedBlock`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.ForcingRegion`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.GoodEqual`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.IsSpecial`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.SpecialSizes`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.card_parts_eq_ceilDiv`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.forcingRegion_exhaustion`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.forcingRegions_decompose`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.goodEqual_univ_iff_old`
- Truth anchor: `D5/S3/Combinatorics/Graph/SpecialPartition/Partition.isSpecial_iff_goodEqual_of_dvd`
