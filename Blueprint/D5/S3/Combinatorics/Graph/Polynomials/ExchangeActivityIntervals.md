# Activity intervals under reciprocal exchange

## Abstract

Reciprocal unit exchange controls nearest centers and activity intervals in finite families of integer vectors.

**Theorem 1.1 (An interval center is nearest).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.isNearest_of_mem_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.isNearest_of_mem_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a symmetric-exchange family, a lattice point in the activity interval of a member has that member as a nearest center in Manhattan distance. An improving exchange would violate activity at the later of the two changed labels.

**Theorem 1.2 (A common ordered prefix).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.orderedLabels_split_of_rank_agreement`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.orderedLabels_split_of_rank_agreement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If the same labels lie at or below the cutoff in both rank embeddings and their ranks agree, the two sorted label lists start with the same list of those labels.

**Theorem 1.3 (An interval contains each target).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.exists_nearest_mem_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.exists_nearest_mem_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite nonempty symmetric-exchange family, suppose the order assignment has the common-prefix transfer property. Every lattice point lies in an activity interval of a nearest member. A signed lexicographic maximum among the nearest members gives a center.

**Theorem 1.4 (The fixed-order partition).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.existsUnique_mem_interval_fixed_order`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.existsUnique_mem_interval_fixed_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite nonempty symmetric-exchange family and a fixed order of coordinates, each lattice point lies in the activity interval of exactly one member.

**Theorem 1.5 (Reciprocal transfers force disjoint intervals).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.intervals_disjoint_of_prefix_transfer`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.intervals_disjoint_of_prefix_transfer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose two members of a symmetric-exchange family admit opposite transfers between an earlier common-prefix label and a coordinate on which they differ. Their activity intervals are disjoint.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.existsUnique_mem_interval_fixed_order`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.exists_nearest_mem_interval`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.intervals_disjoint_of_prefix_transfer`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.isNearest_of_mem_interval`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/ExchangeActivityIntervals.orderedLabels_split_of_rank_agreement`
- Dependency: [D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange](../../Matroids/Polymatroids/PartitionCountExchange.md)
