# A physical two-spinor companion is separated from the quotient optimum

## Abstract

A physical two-spinor companion is separated from the quotient optimum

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

**Theorem 1.3 (The actual retained Gram is excluded throughout a strict gap).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The retained space contains three positive reference modes. The generic Frobenius estimate and the literal quadratic Gram identity turn the two-row null vector into an obstruction. The full Fourier-to-affine and positive block transport are documented separately.

**Theorem 1.4 (The strict rank obstruction tolerates a small source perturbation).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The weakened dual controls the total leakage while the entrywise normalized source error provides extra Frobenius slack. The formal endpoint consumes these explicit inequalities rather than assuming stationarity or solving RT generally.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.actual_matrix_rank_two_margin`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.perturbed_actual_rank_two_margin`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.squared_phase_distance`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientRankGap.two_rows_have_kernel`
