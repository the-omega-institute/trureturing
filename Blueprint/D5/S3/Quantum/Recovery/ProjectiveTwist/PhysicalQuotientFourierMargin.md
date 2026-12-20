# A physical rank-two source has an exact quotient-positive Fourier margin

## Abstract

A physical rank-two source has an exact quotient-positive Fourier margin

**Theorem 1.1 (The four-mode source is the literal two-spinor Gram).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.actual_source_gram`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.actual_source_gram` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The source has weights three quarters and one quarter in two Fourier modes. These are the squared norms of the two literal spinor components. The companion chart begins with actual source rays, not an unphysical Hermitian comparison matrix.

**Theorem 1.2 (The two scalar relaxation minima are one ninth and forty-nine over one hundred fifty-six).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.scalar_relaxation_optima`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.scalar_relaxation_optima` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each four-mode simplex has an exact dual and an attaining weight vector. Squaring the source convolves its coefficients before checking companion positivity. The loose scalar optimizer gives an opposite-label quotient of fourteen ninths, which exceeds the modulus bound for a unit-diagonal positive companion.

**Theorem 1.3 (The attaining witness yields the actual off-diagonal phase mixture).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_literal_coherent`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_literal_coherent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication of literal Fourier readouts wraps coefficients modulo four exactly. The nontrivial fourth-root identity yields the correct complex coherent entry at each ordered off-diagonal difference, not just its modulus.

**Theorem 1.4 (A positive unit-diagonal companion attains the calibration at forty-nine over one hundred fifty-six).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_matrix_attainment`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_matrix_attainment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the quarter-latitude source, the companion is a sum of three Fourier outer products with positive weights. The calibrated matrix is the positive outer product of the first nonconstant Fourier mode scaled by forty-nine over one hundred fifty-six. The witness uses three companion modes.

**Theorem 1.5 (The literal Fourier perturbation uses twelve off-diagonal terms).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.entrywise_fourier_error`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.entrywise_fourier_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two compared squared-source tables have equal diagonals. A unit-modulus probe weighs each of the sixteen ordered entries by one sixteenth. If the companion entries have modulus at most one, the three-quarters bound follows from the twelve off-diagonal discrepancies.

**Theorem 1.6 (The Fourier margin excludes a quantitative noncirculant neighborhood).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.matrix_perturbed_quotient_margin`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.matrix_perturbed_quotient_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Keep the same Fourier probes on the positive unit-diagonal companion matrix. Assume that each companion entry has modulus at most one. The perturbed squared source keeps the reference diagonal, and its off-diagonal discrepancies are bounded by η. Positivity of the calibrated table then forces t≥49/156−(41/13)η, so t exceeds one quarter when η<5/246.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.actual_source_gram`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.entrywise_fourier_error`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.matrix_perturbed_quotient_margin`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_literal_coherent`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.quotient_matrix_attainment`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalQuotientFourierMargin.scalar_relaxation_optima`
- Dependency: [D5/S3/Quantum/Recovery/ProjectiveTwist/PhysicalLatitudeSupplier](PhysicalLatitudeSupplier.md)
