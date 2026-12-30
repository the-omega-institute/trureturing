# Actual unit-box rank-two free-span defect witness

## Abstract

CategoricalRankTwoDefectWitness

**Definition 1.1 (Literal intrinsic rank-two defect matrix).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witnessMatrix`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witnessMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four first columns are duplicate free types, and the final two have positive height. The two free types are a tilted period column and a horizontal unit column.

**Definition 1.2 (Integer target on the exposed height-zero face).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witnessTarget`

*Formalization.* `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witnessTarget` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The horizontal remainder in the integer target permits a strictly interior real solution on all four free coordinates.

**Theorem 1.3 (Original lattice is onto).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_matrix_surj`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_matrix_surj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Explicit signed coefficients solve every integral row target using literal original columns.

**Theorem 1.4 (The attained full-minor cap is B).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_exact_cap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_exact_cap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Combining duplicate original types reduces the full-panel determinant analysis to four column types. The maximum is B whenever d is at most B and B is positive; the attained panel consists of columns zero, four and five.

**Theorem 1.5 (Strict real unit-box witness).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_real_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_real_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two positive horizontal coefficients defined by period and remainder are strictly between zero and one, and the two final coefficients vanish at this displayed real point.

**Theorem 1.6 (Final columns vanish in every feasible unit-box table).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_forced_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_forced_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual height equation is zero and both final nonnegative coordinates have height one.

**Theorem 1.7 (The actual free set is exactly the first four columns).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_free_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_free_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The strict witness proves all first four coordinates free and the height argument excludes every other coordinate.

**Theorem 1.8 (Actual face base vanishes).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_face_base_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_face_base_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Protected faceBase is zero because every actual forced coordinate has zero value, and it is zero by definition on all free columns.

**Theorem 1.9 (Exact actual free-column lattice).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_face_range_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_face_range_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The image of the literal actual free matrix consists precisely of vectors with first entry divisible by d, arbitrary second entry and last entry zero. Both directions use actual free column witnesses.

**Theorem 1.10 (Exact actual minimal-face signed period).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_signed_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_signed_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signed scale subgroup of the protected face residual consists precisely of multiples of d.

**Theorem 1.11 (Actual integral free-image rank equals two).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_free_rank_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_free_rank_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact actual free-column image agrees with the range of an injective two-column integral basis, allowing the dimension to be computed.

**Theorem 1.12 (Two actual endpoint-forced coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_forced_count_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_forced_count_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An explicit finite equivalence enumerates exactly the two forced columns of the literal real unit-box fibre.

**Theorem 1.13 (Exact bounded nonnegative integer scale spectrum).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_bounded_scale_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_bounded_scale_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any nonnegative integral multiple of d, an explicit bounded table realizes the scaled target; the height and first horizontal equation force divisibility at every feasible scale.

**Theorem 1.14 (Exact rank-two free span with one forced excess at arbitrary period and cap).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.actual_rank_two_one_excess_witness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.actual_rank_two_one_excess_witness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive d at most B, the actual original rank-three onto matrix with unit caps has exact cap B and a nonempty real fibre, free image rank two, two forced columns, and both signed and bounded feasible-scale spectra precisely the period multiples. This proves the sharp intrinsic rank-two and codimension-one witness, not a defect-preserving literal categorical realization or a classification of every higher-dimensional fibre.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.actual_rank_two_one_excess_witness`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witnessMatrix`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witnessTarget`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_forced_count_two`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_free_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_free_rank_two`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_actual_signed_period`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_bounded_scale_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_exact_cap`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_face_base_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_face_range_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_forced_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_matrix_surj`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalRankTwoDefectWitness.witness_real_strict`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod](../CategoricalFaceDefectPeriod.md)
