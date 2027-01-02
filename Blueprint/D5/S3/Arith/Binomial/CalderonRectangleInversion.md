# Calderon rectangle inversion

## Abstract

Exact two-sided finite shifted-binomial product inversion and actual normalized Gaussian rectangular specialization in both lattice directions.

**Definition 1.1 (generalizedChoose).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose`

*Formalization.* `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal complex falling-factorial generalized binomial coefficient.

**Theorem 1.2 (generalizedChoose zero).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Degree-zero generalized binomial is one.

**Theorem 1.3 (generalizedChoose product).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose_product`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Concatenating falling factors yields the exact ordinary-binomial composition multiplier.

**Definition 1.4 (rowKernel).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel`

*Formalization.* `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual finite shifted row product with constant normalization power.

**Theorem 1.5 (rowKernel diagonal).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_diagonal`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_diagonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Diagonal entries of the row product kernel are one.

**Theorem 1.6 (rowKernel product).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_product`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of two triangular entries is the direct entry times the D-fold ordinary binomial power.

**Definition 1.7 (mu).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu`

*Formalization.* `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Recursive integer Möbius coefficient from the known Boolean Segre-power recurrence.

**Theorem 1.8 (mu zero).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reciprocal recurrence starts at one.

**Theorem 1.9 (mu recurrence).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact finite integer recurrence for the universal inversion weights.

**Theorem 1.10 (mu convolution).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_convolution`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_convolution` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integer coefficient sequence annihilates every nonzero binomial-power convolution.

**Theorem 1.11 (rowKernel inverse sum).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_inverse_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_inverse_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact right inverse finite sum for every shifted row product kernel.

**Theorem 1.12 (rowKernel inverse left sum).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_inverse_left_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_inverse_left_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact left inverse finite sum for every shifted row product kernel.

**Definition 1.13 (normalizedSource).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.normalizedSource`

*Formalization.* `D5/S3/Arith/Binomial/CalderonRectangleInversion.normalizedSource` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal Calderon ordinary-factorial normalized Gaussian rectangular coefficient.

**Theorem 1.14 (row falling source).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.row_falling_source`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.row_falling_source` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite reflected falling product agrees with ascending literal rectangle factors.

**Theorem 1.15 (actual normalized rowKernel).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_normalized_rowKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_normalized_rowKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual normalized Gaussian source equals the shifted row kernel.

**Theorem 1.16 (actual rectangle row inverse).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_row_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_row_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Right inverse identity for the literal Gaussian normalized row rectangle.

**Theorem 1.17 (actual rectangle row inverse left).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_row_inverse_left`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_row_inverse_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Left inverse identity for the literal Gaussian normalized row rectangle.

**Theorem 1.18 (actual normalized colKernel).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_normalized_colKernel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_normalized_colKernel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rotated column product equals the literal Gaussian normalized rectangle.

**Theorem 1.19 (actual rectangle col inverse).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_col_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_col_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Right inverse identity for the literal Gaussian normalized column rectangle.

**Theorem 1.20 (actual rectangle col inverse left).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_col_inverse_left`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_col_inverse_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Left inverse identity for the literal Gaussian normalized column rectangle.

**Definition 1.21 (sourceNormalizer).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.sourceNormalizer`

*Formalization.* `D5/S3/Arith/Binomial/CalderonRectangleInversion.sourceNormalizer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact lower-size arithmetic rectangle factor divided by ordinary factorial powers.

**Theorem 1.22 (normalized eq gaussian source).**

Lean statement: `D5/S3/Arith/Binomial/CalderonRectangleInversion.normalized_eq_gaussian_source`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonRectangleInversion.normalized_eq_gaussian_source` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal normalized rectangle equals the existing Gaussian source ratio times its explicit lower-size normalization.

## References

- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_normalized_colKernel`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_normalized_rowKernel`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_col_inverse`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_col_inverse_left`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_row_inverse`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.actual_rectangle_row_inverse_left`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose_product`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.generalizedChoose_zero`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_convolution`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_recurrence`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.mu_zero`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.normalizedSource`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.normalized_eq_gaussian_source`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_diagonal`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_inverse_left_sum`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_inverse_sum`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.rowKernel_product`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.row_falling_source`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonRectangleInversion.sourceNormalizer`
- Dependency: [D5/S3/Arith/Binomial/CalderonBarnesRectangle](CalderonBarnesRectangle.md)
