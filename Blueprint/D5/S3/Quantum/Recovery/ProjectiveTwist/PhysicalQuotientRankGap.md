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

Assume δ≥0, t=49/156+δ, leakage ℓ≤39δ/4, o≤(4t−ℓ)ℓ, r≤ℓ², p≥0 and p²=(4δ−ℓ)²+2o+r. If the Frobenius distance from the retained two-row Gram to diag(38/13,22/39,20/39) is at most err for 0≤err≤2(p+4δ), a common null vector gives t>49/156+1/404.

**Theorem 1.4 (Perturbed leakage and error bounds give a rank-two margin of 1/500).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume 0≤η≤1/20000, t=49/156+δ, 0≤ℓ≤(39/4)(δ+(41/13)η), o≤(4t−ℓ)ℓ, r≤ℓ², p≥0 and p²=(4δ−ℓ)²+2o+r. If the distance to the same reference Gram is at most err for 0≤err≤2(p+4|δ|+8η), the margin is t>49/156+1/500.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.squared_phase_distance`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.two_rows_have_kernel`
