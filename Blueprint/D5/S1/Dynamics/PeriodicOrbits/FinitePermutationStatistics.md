# Period counts and invariant subsets of finite permutations

## Abstract

Fixed points of positive powers give least-period counts, and selections of whole cycles give invariant-subset counts.

**Definition 1.1 (Least-period count).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodCount`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation σ of a Fintype α and a natural j, this is the Fintype cardinality of OrbitCounting.Stratum for the underlying self-map and period j. In particular period zero has count zero.

**Definition 1.2 (Finite period vector).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodVector`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodVector` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation σ of a Fintype α and a natural m, this function from Fin m to ℕ assigns periodCount σ (i.val + 1) to i.

**Theorem 1.3 (Period counts give cycle multiplicities).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLengthMultiplicity_eq_periodCount_div`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLengthMultiplicity_eq_periodCount_div` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and every natural j, FiniteSelfMapConjugacy.cycleLengthMultiplicity of the underlying self-map at j equals periodCount φ j divided by j in ℕ.

**Definition 1.4 (Signed divisor transform).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For B from ℕ to ℕ and j in ℕ, this integer sums μ(j / d) times the integer cast of B(d) over j.divisors. The divisor finset is empty at j = 0.

**Theorem 1.5 (Möbius inversion recovers the least-period count).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion_eq_periodCount`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion_eq_periodCount` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let σ permute a Fintype α and let B from ℕ to ℕ satisfy B(d) = Nat.card of the subtype of x in α with σᵈ(x) = x for every positive natural d. At every natural j, periodInversion B j equals the integer cast of periodCount σ j. At positive j the divisor sum is OrbitCounting.delta applied to fixedCount. The identities delta_fixed_count, multiplicity_eq_orbit_card and stratum_card identify it with the stratum cardinality.

**Theorem 1.6 (Divisibility, support and total of the transform).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion_spec`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let σ permute a Fintype α of cardinality N and let B from ℕ to ℕ give Nat.card of the fixed-point subtype of σᵈ at every positive natural d. Then for every natural j, periodInversion B j is nonnegative and divisible by the integer cast of j. It vanishes for j > N, and its sum over the inclusive interval from 1 to N equals the integer cast of N.

**Definition 1.7 (The type of cycles).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.PermCycle`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.PermCycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of any type α, this is the quotient of α by Equiv.Perm.SameCycle.setoid φ. A fixed point gives a singleton cycle.

**Definition 1.8 (The cycle containing a point).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleAt`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleAt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of any type α, cycleAt maps a point x of α to its quotient class in PermCycle φ.

**Definition 1.9 (The subtype of invariant subsets of a given size).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.FixedSizedSubsets`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.FixedSizedSubsets` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of any type α and a natural k, this is the subtype of Finset α consisting of s with s.map φ.toEmbedding = s and s.card = k.

**Definition 1.10 (The finset of all cycles).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.allCycles`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.allCycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α, the image of the universal finset under cycleAt φ gives a Finset of PermCycle φ.

**Definition 1.11 (The points in a cycle).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cyclePoints`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cyclePoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and c in PermCycle φ, this Finset of α consists of the points whose cycleAt φ equals c.

**Definition 1.12 (Cycle length).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLength`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLength` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and c in PermCycle φ, the length is the natural cardinality of cyclePoints φ c.

**Definition 1.13 (The union of selected cycles).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.unionOfCycles`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.unionOfCycles` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and t in Finset (PermCycle φ), the union is the Finset of α whose points have cycleAt φ in t.

**Definition 1.14 (Invariant subsets correspond to cycle selections).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.fixedSubsetsEquiv`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.fixedSubsetsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α, this equivalence takes the subtype of s in Finset α with s.map φ.toEmbedding = s to Finset (PermCycle φ). It sends s to its image under cycleAt φ. The inverse takes the union of the selected cycles.

**Theorem 1.15 (The lengths of selected cycles add).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.card_unionOfCycles`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.card_unionOfCycles` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and any t in Finset (PermCycle φ), the cardinality of unionOfCycles φ t equals the sum of cycleLength φ c over c in t.

**Definition 1.16 (Selections with prescribed total length).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleSelections`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleSelections` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and a natural k, this finset of finsets of PermCycle φ filters the powerset of allCycles φ to the selections whose lengths sum to k.

**Definition 1.17 (The equivalence at fixed size).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.fixedSizedSubsetsEquiv`

*Formalization.* `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.fixedSizedSubsetsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and a natural k, this equivalence takes FixedSizedSubsets φ k to the subtype of selections belonging to cycleSelections φ k. The union cardinality identity transports the size condition.

**Theorem 1.18 (A cycle has the least period of its points).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLength_cycleAt`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLength_cycleAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and x in α, cycleLength φ (cycleAt φ x) equals the minimal period of x under the underlying self-map. Iterating x through the phases of that period enumerates the fiber of cycleAt over cycleAt φ x.

**Theorem 1.19 (The cardinality of a length fiber).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.card_cyclesOfLength`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.card_cyclesOfLength` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and a positive natural j, the cardinality of allCycles φ filtered by cycleLength φ c = j equals cycleLengthMultiplicity of the underlying self-map at j.

**Theorem 1.20 (The invariant-subset coefficient).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.nat_card_fixedSizedSubsets_eq_coeff`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.nat_card_fixedSizedSubsets_eq_coeff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α of cardinality N and every natural k, Nat.card of FixedSizedSubsets φ k is the degree-k coefficient in Polynomial ℕ of the product over 1 ≤ j ≤ N of (1 + Xʲ) raised to cycleLengthMultiplicity of the underlying self-map at j. Each cycle contributes a choice of weight zero or its full length.

**Theorem 1.21 (The coefficient as a sum over partitions).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.coeff_cycleProduct_eq_partitionBinomial`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.coeff_cycleProduct_eq_partitionBinomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let C map ℕ to ℕ and vanish at every j > N, where N is natural. For every natural k, the degree-k coefficient in Polynomial ℕ of the product over 1 ≤ j ≤ N of (1 + Xʲ) raised to C(j) equals the sum over p in Nat.Partition k of the product over 1 ≤ j ≤ k of C(j).choose (p.parts.count j). Mathlib's Nat.Partition.genFun_eq_tprod and Nat.Partition.coeff_genFun give the reindexing, with weight one at each length absent from p.

**Theorem 1.22 (Cycle counts vanish above the carrier size).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLengthMultiplicity_eq_zero_of_card_lt`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLengthMultiplicity_eq_zero_of_card_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and a natural j strictly larger than Fintype.card α, cycleLengthMultiplicity of the underlying self-map at j is zero.

**Theorem 1.23 (The invariant-subset binomial sum).**

Lean statement: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.nat_card_fixedSizedSubsets_eq_partitionBinomial`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.nat_card_fixedSizedSubsets_eq_partitionBinomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a permutation φ of a Fintype α and every natural k, Nat.card of FixedSizedSubsets φ k equals the sum over p in Nat.Partition k of the product over 1 ≤ j ≤ k of the binomial coefficient choosing p.parts.count j cycles from cycleLengthMultiplicity of the underlying self-map at j. This includes k = 0 and sizes larger than the carrier.

## References

- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.FixedSizedSubsets`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.PermCycle`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.allCycles`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.card_cyclesOfLength`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.card_unionOfCycles`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.coeff_cycleProduct_eq_partitionBinomial`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleAt`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLength`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLengthMultiplicity_eq_periodCount_div`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLengthMultiplicity_eq_zero_of_card_lt`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleLength_cycleAt`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cyclePoints`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.cycleSelections`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.fixedSizedSubsetsEquiv`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.fixedSubsetsEquiv`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.nat_card_fixedSizedSubsets_eq_coeff`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.nat_card_fixedSizedSubsets_eq_partitionBinomial`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodCount`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion_eq_periodCount`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodInversion_spec`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.periodVector`
- Truth anchor: `D5/S1/Dynamics/PeriodicOrbits/FinitePermutationStatistics.unionOfCycles`
- Dependency: [D5/S1/Descent/FiniteSelfMapConjugacy](../../Descent/FiniteSelfMapConjugacy.md)
- Dependency: [D5/S1/Dynamics/PeriodicOrbits/OrbitCounting](OrbitCounting.md)
