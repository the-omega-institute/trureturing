# Positive observation multiplier semigroups and exact relative saturation

## Abstract

ObserverMultiplierSemigroup

**Theorem 1.1 (Positive completion is exactly the four literal face marginals of a nonnegative integer table).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.positiveComplete_iff_face`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.positiveComplete_iff_face` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual observeFourHom was defined from the left, right, forward, and reverse pushes. Their supplier equivalences identify every positive completion with the literal anchored face maps.

**Theorem 1.2 (The positive multipliers of an integral target form an additive submonoid of the natural numbers).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.mem_multipliers_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.mem_multipliers_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Adding two nonnegative integer lifts gives a lift of the summed dilation. Zero belongs, so the actual submonoid is defined without a separate signed assumption.

**Theorem 1.3 (Every finite rational table has a strictly positive common integer denominator).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.finite_rational_clear`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.finite_rational_clear` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product of the individual positive denominators clears every entry exactly. The integer numerator table and common multiplier are constructed without a floating point approximation.

**Theorem 1.4 (A rational nonnegative four-face lift exists exactly when a strictly positive integer multiplier is feasible).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rationalComplete_iff_positive_multiplier`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rationalComplete_iff_positive_multiplier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rational pushes use the actual four readout maps and commute with scaling and integer casting. Common-denominator clearing gives the forward direction and division by the positive multiplier gives the converse.

**Theorem 1.5 (Each occupied residue of a positive additive monoid is exactly its least representative plus nonnegative multiples of a chosen period).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.residue_membership`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.residue_membership` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use the minimum of the occupied residue class and integer quotient division; the resulting difference is a nonnegative multiple of the chosen positive monoid element.

**Theorem 1.6 (Every rationally feasible integral target has a finite set of multiplier generators).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rational_target_finitely_generated`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rational_target_finitely_generated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive multiplier a exists by denominator clearing. The representative of each occupied residue, together with a, generates the entire actual multiplier submonoid; the construction has at most a+1 entries.

**Theorem 1.7 (Above the finite Apéry bound, membership is exactly membership in an occupied residue class).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.eventual_residue_membership`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.eventual_residue_membership` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The maximum of the least occupied representatives bounds the onset of the residue rule. Larger integers in the same residue differ by positive multiples of the selected period.

**Theorem 1.8 (Actual positive multiplier feasibility of a rationally feasible integral target is eventually periodic).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rational_target_eventual_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rational_target_eventual_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact finite residue rule applies to the actual positive completion submonoid. This chosen positive period need not be minimal.

**Theorem 1.9 (Strict rational weights on a selected literal support clear to strictly positive integer weights on that support).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_scaled`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_scaled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same common denominator preserves every strict positivity and zero condition and scales each of the four literal observations exactly.

**Theorem 1.10 (Signed multipliers confined to selected columns are exactly multiples of a least positive order).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.signedOn_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.signedOn_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtract nonnegative multiples of a signed reference lift to reduce a multiplier to its remainder. The least positive signed multiplier forces this remainder to vanish.

**Theorem 1.11 (A strict rational support certificate yields eventual equivalence between signed and nonnegative integer completion on those same columns).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_eventual_signed`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_eventual_signed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a signed witness for every occupied residue of a strictly positive reference multiplier. A finite sum of their negative magnitude bounds controls the number of positive reference copies needed to make each witness nonnegative.

**Theorem 1.12 (Under a strict rational selected-column certificate, the exact signed lattice order is the eventual positive multiplier period).**

Lean statement: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_exact_eventual_period`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_exact_eventual_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All signed multipliers are exactly divisible by the least positive one, and beyond the constructed finite saturation threshold every such multiple has a nonnegative integer lift using the selected columns. There is no real-polyhedral face identification or determinant bound claimed in this native module.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.eventual_residue_membership`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.finite_rational_clear`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.mem_multipliers_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.positiveComplete_iff_face`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rationalComplete_iff_positive_multiplier`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rational_target_eventual_period`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.rational_target_finitely_generated`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.residue_membership`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.signedOn_period`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_eventual_signed`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_exact_eventual_period`
- Truth anchor: `D5/S3/Combinatorics/Probability/ObserverMultiplierSemigroup.strictRationalOn_scaled`
- Dependency: [D5/S3/Combinatorics/Probability/TwistedOrderCompletion](TwistedOrderCompletion.md)
