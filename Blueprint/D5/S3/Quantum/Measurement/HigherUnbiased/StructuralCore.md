# Structural core of higher-order unbiased measurements

## Abstract

Native centered finite difference, Hermitian cycle residual, positive trace-square and Appell cores of the all-order algebraic/spectral unbiased measurement equivalence.

Designolle and Farkas, arXiv:2609.20728, Section VI, leave the equivalence of algebraic and spectral k-fold unbiased measurements open in arbitrary higher-order nonbinary settings. The accompanying analytic proof uses exact block-resolvent paths, centered moments, interlacing and Hermitian cycle isolation. This module kernel-checks specific algebraic core steps, not the complete selected-measurement all-order equivalence or global incompatibility conjecture.

**Theorem 1.1 (Nonconstant polynomial substitution is injective).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.comp_injective_nonconstant`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.comp_injective_nonconstant` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference of composed polynomials can vanish only if the difference is zero or the substitution is constant. A strictly positive natural degree excludes the second case.

**Theorem 1.2 (Hermitian cycle residual vanishes under the exact substituted characteristic polynomial).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.hermitian_cycle_residual_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.hermitian_cycle_residual_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cancel the nonconstant substituted polynomial in the characteristic equation. The Hermitian residual has the characteristic polynomial of zero, hence all eigenvalues zero and the matrix itself zero. This is the spectral-to-algebraic Schur determinant isolation step.

**Theorem 1.3 (A singleton centered matrix factor vanishes under independent summation).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.singleton_setting_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.singleton_setting_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a fixed left and right word, summing a single centered factor with zero total annihilates the product by left and right distributivity. Noncommuting factors are never exchanged.

**Theorem 1.4 (The zero linear term forces the centered coefficient high-difference cutoff).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.centered_coeff_diff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.centered_coeff_diff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The a-th forward difference of A^s is A^s(A-1)^a. Divisibility of A-1 by X squared makes every coefficient below 2a vanish. This is the formal polynomial version of the analytic argument that centered power sums of degree m have setting-count degree at most floor(m/2).

**Theorem 1.5 (The literal normalized truncated kernel has the required finite difference cutoff).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.actual_centered_coeff_diff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.actual_centered_coeff_diff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The truncated exp(X/n) multiplied by (1-X/n) has constant one and zero linear coefficient. The preceding theorem applies to its powers; coefficients through the truncation degree match the normalized centered target generating series.

**Theorem 1.6 (A zero average Hermitian trace square is pointwise zero).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.average_hermitian_square_zero_pointwise`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.average_hermitian_square_zero_pointwise` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The trace of a matrix's conjugate-transpose Gram is the sum of squared complex coordinate norms. A finite sum of these nonnegative quantities can vanish only if every matrix does. Hermitian squares are precisely their Gram squares. This verifies the zero-average-to-pointwise-polynomial-annihilation step, separate from the analytic moment computation.

**Theorem 1.7 (The actual padded spectral polynomial satisfies the Appell derivative identity).**

Lean statement: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.paddedCentered_appell`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.paddedCentered_appell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The coefficients of the literal padded polynomial are (-1)^j times choose(m,j) times the falling factorial (n)_j divided by n^j. Differentiating the (X+1) powers and applying the binomial coefficient multiplication identity gives p'_(m+1)=(m+1)p_m. The analytic parent proof uses this to obtain each top Gram eigenspace diagonal block I/k.

## References

- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.actual_centered_coeff_diff_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.average_hermitian_square_zero_pointwise`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.centered_coeff_diff_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.comp_injective_nonconstant`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.hermitian_cycle_residual_zero`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.paddedCentered_appell`
- Truth anchor: `D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore.singleton_setting_zero`
