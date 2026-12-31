# Positive Gram rotation and categorical collision kernels

## Abstract

PositiveCollisionGram

This module formalizes complete structural Gram factor and categorical probability transfer by exact Householder reflection and common-axis coefficients. It imports the actual RationalGramAnchor supplier, with real and rational coefficient versions. The separate graph construction, all-distance high-girth coverage, and the existence of arbitrary bounded spectrahedral parent fibers remain in the written upstream theorem; no native claim about those components is made here.

**Theorem 1.1 (Householder preserves every Gram product).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.reflect_dot`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.reflect_dot` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact reflection subtracts the scalar projection twice and leaves the full dot product unchanged over an ordered field.

**Theorem 1.2 (Householder maps one unit vector to another).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.reflect_unit_to_unit`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.reflect_unit_to_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual difference vector determines a nonzero denominator unless the axes already coincide.

**Theorem 1.3 (Exact unit-axis change of coordinates).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.rotate_axis`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.rotate_axis` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Identity and nonidentity cases give a rationally defined rotation without numerical approximation.

**Theorem 1.4 (Axis rotation preserves linear combinations).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.rotate_linear`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.rotate_linear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every common-axis coefficient row transforms exactly with its original coefficients.

**Theorem 1.5 (Rational stereographic axis has unit norm).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveAxis_unit`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.positiveAxis_unit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicit finite-coordinate formula gives a unit vector using rational operations only.

**Theorem 1.6 (Rational stereographic axis is uniformly positive).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveAxis_lower`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.positiveAxis_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dimension-dependent bound on the integer parameter yields a strict positive coordinate margin.

**Theorem 1.7 (Conical Gram has a strict positive factor in the same dimension).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.cone_factor`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.cone_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every row close enough to the common axis becomes strictly positive without adding columns.

**Theorem 1.8 (Full-rank conical Gram has minimal positive factor).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.cone_factor_minimal`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.cone_factor_minimal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The constructed number of columns equals matrix rank, and every positive factor obeys the rank lower bound.

**Theorem 1.9 (Actual separated Gram increases factor dimension by one).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.separated_factor_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.separated_factor_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consumes RationalGramAnchor.separated; rational or real Householder aligns the unit anchor and extracts all perpendicular rows.

**Theorem 1.10 (Two actual orthogonal axes increase factor dimension by two).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.double_separated_factor_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.double_separated_factor_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Iterates the exact separated-block Gram factor equivalence.

**Theorem 1.11 (Left-invertible coefficient table preserves factor dimension).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.pushGram_factor_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.pushGram_factor_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full rectangular coefficient matrix and its supplied left inverse transfer all finite Gram factorizations both ways.

**Theorem 1.12 (Common-axis positive factor spectrum is the input Gram spectrum plus two).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_positive_factor_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_positive_factor_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the actual double separated Gram and a left-invertible common-axis table, every admissible factor dimension is transferred in both directions, over rational and real ordered fields.

**Theorem 1.13 (Actual double-axis coefficient Gram has rank plus two).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consumes the protected separated-rank theorem and exact coefficient left inverse.

**Theorem 1.14 (Diagonal collision normalization preserves PSD both ways).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_psd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_psd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero coordinate scales yield an inverse congruence on full Gram matrices.

**Theorem 1.15 (Literal observation mask is preserved by row rescaling).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_mask_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_mask_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every prescribed entry equality transfers exactly under the fixed nonzero diagonal factors.

**Theorem 1.16 (Positive factor dimension is unchanged by positive row scaling).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_positiveFactor_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_positiveFactor_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplication by positive scales and their inverses preserves strict factor entries.

**Theorem 1.17 (Protected unit-anchor rank is retained by collision scaling).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.anchor_rescale_rank`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.anchor_rescale_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consumes actual RationalGramAnchor.unitAttach and unitAttach_rank, not another definition of that normalization.

**Theorem 1.18 (Positive row-stochastic realization has the prescribed collision Gram).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.collision_factor`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.collision_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A uniform rational axis and perpendicular unit directions give all positive probabilities whose sum is one, with the exact prescribed Gram congruence.

**Theorem 1.19 (The actual uniform anchor forces the minimum alphabet size).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.collision_factor_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.collision_factor_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The row norm of one anchor and Cauchy–Schwarz prove the constructed alphabet is optimal.

**Theorem 1.20 (Actual two-axis Gram transfers into minimum-alphabet collision kernels).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_collision_minimum`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_collision_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Uses a Gram factor of the actual separated parent, verifies its axis norms and orthogonality, and produces strictly positive categorical distributions.

**Theorem 1.21 (Every stochastic factor obeys the same alphabet lower bound).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.any_alphabet_lower`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.any_alphabet_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The bound also holds for signed rows with sum one, so it applies to every nonnegative probability realization.

**Theorem 1.22 (Rational positive Gram factors prove actual real PSD).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveFactor_rational_psd`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.positiveFactor_rational_psd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Consumes the protected RationalGramAnchor.realCast and Mathlib positive semidefinite Gram theorem.

**Theorem 1.23 (Rational positive factors transfer into real positive factors).**

Lean statement: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveFactor_real_cast`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/PositiveCollisionGram.positiveFactor_real_cast` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every rational factor entry remains strictly positive after the exact rational-to-real inclusion.

## References

- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.anchor_rescale_rank`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.any_alphabet_lower`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.collision_factor`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.collision_factor_minimum`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.cone_factor`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.cone_factor_minimal`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_collision_minimum`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_positive_factor_iff`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.double_axis_rank`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.double_separated_factor_iff`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveAxis_lower`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveAxis_unit`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveFactor_rational_psd`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.positiveFactor_real_cast`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.pushGram_factor_iff`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.reflect_dot`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.reflect_unit_to_unit`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_mask_iff`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_positiveFactor_iff`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.rescale_psd_iff`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.rotate_axis`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.rotate_linear`
- Truth anchor: `D5/S3/QuadraticForms/PositiveCollisionGram.separated_factor_iff`
- Dependency: [D5/S3/QuadraticForms/RationalGramAnchor](RationalGramAnchor.md)
