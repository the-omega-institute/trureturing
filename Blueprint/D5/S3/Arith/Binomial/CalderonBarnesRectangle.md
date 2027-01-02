# Calderon Barnes rectangle core

## Abstract

Exact finite mixed corner identities, literal Gaussian source specialization and successive row and column quotient recurrences.

**Definition 1.1 (cell).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.cell`

*Formalization.* `D5/S3/Arith/Binomial/CalderonBarnesRectangle.cell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal multiplicative mixed difference of a two-dimensional grid.

**Definition 1.2 (corner).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.corner`

*Formalization.* `D5/S3/Arith/Binomial/CalderonBarnesRectangle.corner` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The four corner product at arbitrary rectangular cutoffs.

**Definition 1.3 (rectProd).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.rectProd`

*Formalization.* `D5/S3/Arith/Binomial/CalderonBarnesRectangle.rectProd` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual finite product over all coordinate cells of a rectangle.

**Theorem 1.4 (cross cancel).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.cross_cancel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.cross_cancel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Six-factor commutative group cancellation for adjacent corner products.

**Theorem 1.5 (column telescope).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.column_telescope`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.column_telescope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact arbitrary-height one-column telescoping identity.

**Theorem 1.6 (mixed telescope).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.mixed_telescope`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.mixed_telescope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite mixed difference product telescopes exactly to the four corners.

**Definition 1.7 (unitSource).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource`

*Formalization.* `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Translated rectangle ratio with positive-coordinate unit cells.

**Definition 1.8 (barnesRatio).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.barnesRatio`

*Formalization.* `D5/S3/Arith/Binomial/CalderonBarnesRectangle.barnesRatio` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual ratio of mixed corner products with arithmetic source offsets.

**Theorem 1.9 (exact ratio).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.exact_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.exact_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact equality of the unit source ratio and mixed corner ratio from a single-cell identity.

**Theorem 1.10 (barnes eight factors).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.barnes_eight_factors`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.barnes_eight_factors` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The eight corner factors after literal natural-coordinate subtraction cancellation.

**Theorem 1.11 (unitSource col succ).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource_col_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource_col_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact successive-column ratio of a generic rectangular source.

**Theorem 1.12 (unitSource row succ).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource_row_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource_row_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact successive-row ratio of a generic rectangular source.

**Definition 1.13 (gaussianCell).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussianCell`

*Formalization.* `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussianCell` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal nonzero Gaussian complex coordinate cell as a unit.

**Definition 1.14 (gaussianSource).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussianSource`

*Formalization.* `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussianSource` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal Calderon Gaussian rectangle coefficient as a quotient of complex finite products.

**Theorem 1.15 (gaussian unit source).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_unit_source`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_unit_source` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unit coefficient agrees with the actual complex Gaussian product.

**Theorem 1.16 (gaussian barnes exact).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_barnes_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_barnes_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual source specialization under the explicit one-cell Barnes mixed identity.

**Theorem 1.17 (gaussian source col succ).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_col_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_col_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal Gaussian successive-column product quotient.

**Theorem 1.18 (gaussian source row succ).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_row_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_row_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal Gaussian successive-row product quotient.

**Theorem 1.19 (gaussian source zero left).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_zero_left`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_zero_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact original boundary convention for zero lower width.

**Theorem 1.20 (gaussian source zero right).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_zero_right`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_zero_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact original boundary convention for zero lower height.

**Theorem 1.21 (gaussian barnes eight).**

Lean statement: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_barnes_eight`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_barnes_eight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact eight-factor Gaussian specialization with source-coordinate constraints and explicit Barnes cell relation.

## References

- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.barnesRatio`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.barnes_eight_factors`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.cell`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.column_telescope`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.corner`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.cross_cancel`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.exact_ratio`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussianCell`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussianSource`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_barnes_eight`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_barnes_exact`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_col_succ`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_row_succ`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_zero_left`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_source_zero_right`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.gaussian_unit_source`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.mixed_telescope`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.rectProd`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource_col_succ`
- Truth anchor: `D5/S3/Arith/Binomial/CalderonBarnesRectangle.unitSource_row_succ`
