# Symmetric exchange of integral partition counts

## Abstract

Integral polymatroid bases admit reciprocal unit transfers. Counting matroid basis elements within parts gives exactly the integral bases of the associated partition rank.

**Theorem 1.1 (Symmetric exchange of integral bases).**

Lean statement: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.symmetric_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.symmetric_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a normalized monotone submodular integer rank on a finite label set, take two nonnegative integer bases and a label where the first has a surplus over the second. There is a deficit label such that transferring one unit from the surplus to the deficit in the first base, and in the opposite direction in the second, preserves both base conditions.

**Theorem 1.2 (Projection of a matroid basis).**

Lean statement: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.groupedCount_isIntegralBase`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.groupedCount_isIntegralBase` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a matroid on a finite type and a map to a finite label set, count basis elements in each fiber. These counts satisfy the rank inequalities given by the matroid ranks of unions of fibers, with equality for the full label set.

**Theorem 1.3 (Realization of integral partition counts).**

Lean statement: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.exists_base_groupedCount`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.exists_base_groupedCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every integral base of the partition rank is realized by a matroid basis with those counts. Rado's independent-transversal criterion supplies a distinct representative for each unit of demand in each fiber. Total rank equality makes the resulting independent set a basis.

**Theorem 1.4 (Exchange after splitting off a singleton).**

Lean statement: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.refined_singleton_exchange`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.refined_singleton_exchange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take an omitting basis and a retaining basis for an element forced in every realization of the retaining basis's original counts. Split the element into its own part. Symmetric exchange yields a label different from the original label of the element and realizes reciprocal transfers in the original counts. The new basis for the omitting counts retains the element, and the new basis for the retaining counts omits it.

## References

- Truth anchor: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.exists_base_groupedCount`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.groupedCount_isIntegralBase`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.refined_singleton_exchange`
- Truth anchor: `D5/S3/Combinatorics/Matroids/Polymatroids/PartitionCountExchange.symmetric_exchange`
- Dependency: [D5/S3/Combinatorics/Matroids/Rado](../Rado.md)
