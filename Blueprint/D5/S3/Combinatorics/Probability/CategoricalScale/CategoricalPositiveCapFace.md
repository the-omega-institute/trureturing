# Actual positive-cap face and full-free-span equivalence

## Abstract

CategoricalPositiveCapFace

**Theorem 1.1 (Real free-span surjectivity forbids a forced positive-cap coordinate).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_real_free_span_all_free`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_real_free_span_all_free` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start from the protected simultaneous strict-free point. A real solution in free columns cancels one inward endpoint displacement; an explicit positive small step from the finite minimum of all free-coordinate slacks and the moved cap preserves every actual box constraint. This contradicts forcedness.

**Theorem 1.2 (Full integral free rank implies real onto free image).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_integral_free_span_real_surj`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_integral_free_span_real_surj` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the actual integral free-image factorization. At full rank the square image-basis determinant is nonzero over the rationals and hence over the reals, and the own-image onto factor descends to real surjectivity. The integral image need not itself be saturated in this intermediate theorem.

**Theorem 1.3 (Exact full-rank and no-forced-coordinate equivalence).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_full_rank_iff_all_free`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_full_rank_iff_all_free` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an onto integral row map with a nonempty box and every cap positive, actual free-image rank equals original row rank if and only if every coordinate is free. The converse uses the literal actual column partition, with empty forced contribution.

**Theorem 1.4 (Zero codimension gives zero forced count).**

Lean statement: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_zero_codimension_zero_forced`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_zero_codimension_zero_forced` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the actual positive-cap geometric edge case of the defect/period compatibility classification. Zero caps are excluded here, because they can fix coordinates even when the remaining free columns span the entire row space.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_integral_free_span_real_surj`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_full_real_free_span_all_free`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_full_rank_iff_all_free`
- Truth anchor: `D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalPositiveCapFace.actual_positive_cap_zero_codimension_zero_forced`
- Dependency: [D5/S3/Combinatorics/Probability/CategoricalFaceDefectPeriod](../CategoricalFaceDefectPeriod.md)
