# A conditional rank-two Gram margin at the calibrated four-record benchmark

## Abstract

A conditional rank-two Gram margin at the calibrated four-record benchmark

**Theorem 1.1 (The squared Fourier error cancels the mixed leakage).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.squared_phase_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.squared_phase_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Separate the preferred phase mode from the remaining block. Conditional on the displayed block bounds, expanding the squared error cancels both the mixed term and the quadratic leakage term.

**Theorem 1.2 (Two actual complex rows have a nonzero common kernel).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.two_rows_have_kernel`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.two_rows_have_kernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three signed cofactors give a kernel vector. When all three vanish, the explicit dependent-row construction also handles zero rows.

**Theorem 1.3 (Scalar block bounds and Frobenius transport yield a strict rank-two margin).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar block inequalities include t=49/156+δ and leakage ℓ≤39δ/4. The Frobenius distance from the retained two-row Gram to diag(38/13,22/39,20/39) must be at most err, with err≤2(p+4δ) for the scalar error p in the theorem. A common null vector for the two rows then gives t>49/156+1/404.

**Theorem 1.4 (Perturbed leakage and error bounds give a rank-two margin of 1/500).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0≤η≤1/20000 the leakage premise becomes 0≤ℓ≤(39/4)(δ+(41/13)η), and the error bound becomes err≤2(p+4|δ|+8η). With the other displayed block inequalities and the same Frobenius transport bound, the resulting inequality is t>49/156+1/500.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.squared_phase_distance`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.two_rows_have_kernel`
