# Powers and fibers of full cycle partitions

## Abstract

A positive power splits each cycle by a greatest common divisor. Full cycle partitions also determine centralizer orders and permutation fiber sizes.

**Definition 1.1 (The parts produced from one length).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdCycleParts`

*Formalization.* `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdCycleParts` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For natural d and l in that order, this multiset of natural numbers contains gcd(l,d) copies of l / gcd(l,d), using natural division.

**Definition 1.2 (Apply the splitting rule to a partition).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdPowerPartition`

*Formalization.* `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdPowerPartition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For p in Nat.Partition n and any natural d, this gives a Nat.Partition n by binding p.parts with gcdCycleParts d. Each replacement of a positive part has positive sizes and preserves its sum.

**Theorem 1.3 (Cycle splitting on the original support).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.cycleParts_pow_on_support`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.cycleParts_pow_on_support` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let g permute a Fintype α with DecidableEq and let d be a positive natural. Add to (gᵈ).cycleType one singleton part for each point of g.support that becomes fixed under gᵈ. The count of those parts is g.support.card − (gᵈ).support.card in ℕ. The resulting multiset equals g.cycleType bound with gcdCycleParts d. The single-cycle calculation gives the powered length l / gcd(l,d), and disjoint cycle induction combines the multisets.

**Theorem 1.4 (Cycle splitting with all singleton parts included).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.parts_partition_pow`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.parts_partition_pow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation g of a Fintype α with DecidableEq and a positive natural d, (gᵈ).partition.parts equals g.partition.parts bound with gcdCycleParts d. Points already fixed by g contribute one part of size one each on both sides.

**Definition 1.5 (The full cycle partition on Fin n).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition`

*Formalization.* `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation g of Fin n, this is a Nat.Partition n with the same multiset of parts as g.partition, including all singleton parts. Its index uses Fintype.card_fin.

**Theorem 1.6 (The two partition indices give the same equality test).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For permutations g and h of Fin n, finPartition g equals finPartition h if and only if g.partition equals h.partition. Both equalities are determined by the parts multisets.

**Definition 1.7 (The centralizer factor of a full partition).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.centralizerFactor`

*Formalization.* `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.centralizerFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For p in Nat.Partition n, filter its parts to the multiset s of lengths at least two. The natural result is the factorial of n − s.sum times s.prod times the product of (s.count j).factorial over j in s.toFinset. The first factorial accounts for the singleton parts.

**Theorem 1.8 (The factor is invariant under reindexing).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.centralizerFactor_finPartition`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.centralizerFactor_finPartition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any permutation g of Fin n, centralizerFactor applied to finPartition g equals centralizerFactor applied to g.partition.

**Theorem 1.9 (The order of the permutation centralizer).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.nat_card_centralizer_eq_centralizerFactor`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.nat_card_centralizer_eq_centralizerFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation g of a Fintype α with DecidableEq, Nat.card of the subgroup Subgroup.centralizer {g} in Equiv.Perm α equals centralizerFactor g.partition. Filtering out singleton parts recovers g.cycleType, so Equiv.Perm.nat_card_centralizer gives the stated factor.

**Definition 1.10 (The permutations realizing one full partition).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.partitionFiber`

*Formalization.* `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.partitionFiber` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For p in Nat.Partition n, this finset filters the universal finset of Equiv.Perm (Fin n) to the permutations g with finPartition g = p.

**Theorem 1.11 (The fiber size times the centralizer factor is n factorial).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.card_partitionFiber_mul_centralizerFactor`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.card_partitionFiber_mul_centralizerFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every p in Nat.Partition n, (partitionFiber p).card times centralizerFactor p equals n.factorial in ℕ. The nontrivial parts determine the full partition at fixed n, so Equiv.Perm.card_of_cycleType_mul_eq counts exactly this fiber.

**Theorem 1.12 (Every partition is realized on Fin n).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition_surjective`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition_surjective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every natural n, finPartition from Equiv.Perm (Fin n) to Nat.Partition n is surjective. The nontrivial parts have sum at most n and sizes at least two. Equiv.Perm.exists_with_cycleType_iff realizes those parts, and the unused points give the prescribed singleton parts.

**Theorem 1.13 (The partition operation computes positive powers).**

Lean statement: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdPowerPartition_finPartition`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdPowerPartition_finPartition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation g of Fin n and a positive natural d, gcdPowerPartition (finPartition g) d equals finPartition (gᵈ) as a Nat.Partition n. The equality follows from the full multiset identity for parts.

## References

- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.card_partitionFiber_mul_centralizerFactor`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.centralizerFactor`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.centralizerFactor_finPartition`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.cycleParts_pow_on_support`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition_eq_iff`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.finPartition_surjective`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdCycleParts`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdPowerPartition`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.gcdPowerPartition_finPartition`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.nat_card_centralizer_eq_centralizerFactor`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.partitionFiber`
- Truth anchor: `D5/S3/FiniteGroups/PowerMaps/CyclePartitionPower.parts_partition_pow`
