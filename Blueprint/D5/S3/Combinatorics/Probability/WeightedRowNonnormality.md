# Exact weighted two-row observation completion and nonnormality

## Abstract

WeightedRowNonnormality

**Theorem 1.1 (Every integer interior row mass of a complete orbit indicator has a real nonnegative law).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_real`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_real` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale the normalized complete-orbit allocation to the required row amount; both actual word differences vanish by orbit invariance.

**Theorem 1.2 (For a single orbit indicator, positive integer row masses are exactly zero or full orbit size).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_positive_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_positive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An integral allocation preserving both baseline words is constant on the full orbit, and its capacities are one on that orbit and zero elsewhere.

**Theorem 1.3 (The actual signed lattice test for the orbit indicator is the row mass times twistedU h).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_signed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_signed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero reference potential realizes both baseline words; apply the complete residual signed criterion.

**Theorem 1.4 (A nonnormal cyclic return produces a true higher-degree both-order observation hole).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.nonnormal_cyclic_actual_hole`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.nonnormal_cyclic_actual_hole` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full orbit has size strictly larger than the transfer order. Transfer exactly that order as row weight; the real law exists and the actual signed moment vanishes, but integer positive masses have only the two endpoint values.

**Theorem 1.5 (A nonnormal cyclic subgroup forces failure of actual four-face observer normality).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.observer_not_normal_of_nonnormal_cyclic`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.observer_not_normal_of_nonnormal_cyclic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identity-anchor choice with a nonnormalizing return gives a single exact true hole contradicting the global normality predicate.

**Theorem 1.6 (The quaternion pattern kills its central square in the actual twisted abelianization).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.quaternion_pattern_twisted_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.quaternion_pattern_twisted_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The square commutes, the two product orders differ by the central element, and twice the wedge equals the wedge of the commuting square. Therefore the exact twisted lift of the central square is zero.

**Theorem 1.7 (A quaternion-pattern involution also forces actual observer nonnormality).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.observer_not_normal_of_quaternion_pattern`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.observer_not_normal_of_quaternion_pattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The native degree-two true-hole theorem applies to the eligible central square. The external Dedekind classification is not formalized here.

**Theorem 1.8 (Bounded equal-denomination coin intervals realize every integer from zero to their total capacity).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.exists_bounded_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.exists_bounded_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite induction explicitly assigns the smaller of the required total and one capacity, and recursively fills the remaining nonnegative amount.

**Theorem 1.9 (Exact normality criterion for all weighted targets on a fixed row-transfer pair).**

Lean statement: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.transferNormal_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.transferNormal_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All cyclic returns must normalize the generated subgroup, and no strictly positive residual below the group order may annihilate the actual twisted moment. Conversely all orbit sizes then equal the transfer order, and the bounded coin construction supplies every signed feasible residual in the real interval.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.exists_bounded_sum`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_positive_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_real`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.indicator_weighted_signed_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.nonnormal_cyclic_actual_hole`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.observer_not_normal_of_nonnormal_cyclic`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.observer_not_normal_of_quaternion_pattern`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.quaternion_pattern_twisted_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/WeightedRowNonnormality.transferNormal_iff`
- Dependency: [D5/S3/Combinatorics/Probability/RepeatedRowDoubleCosets](RepeatedRowDoubleCosets.md)
- Dependency: [D5/S3/Combinatorics/Probability/WeightedRowOrderCompletion](WeightedRowOrderCompletion.md)
