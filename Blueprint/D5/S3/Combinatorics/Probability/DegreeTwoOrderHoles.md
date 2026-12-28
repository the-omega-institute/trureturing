# Exact positive degree-two group observation hole classification

## Abstract

DegreeTwoOrderHoles

**Theorem 1.1 (Interior integral four-atom words are exactly doubled-atom midpoints).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.interior_word_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.interior_word_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given disjoint cross pairs, a singleton atom would have mass strictly between zero and one. Integer coordinates force repetition within each pair, then exactly the midpoint.

**Theorem 1.2 (Both literal product words have integer coordinates exactly at an involution rectangle midpoint).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.both_integral_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.both_integral_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Group cancellation makes the cross pairs disjoint. Forward intercalate equations determine the involution; reverse equations reduce to commutation with the return product.

**Theorem 1.3 (Every nonnegative real law on two unit input pairs has the exact one-parameter rectangle form).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangleLaw_of_marginals`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangleLaw_of_marginals` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero row or column sum forces every nonnegative cell there to vanish. The four remaining cells have fixed row and column sums, giving the unique parameter.

**Theorem 1.4 (The actual twisted abelianization projects to the ordinary group abelianization).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.projection_U`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.projection_U` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first component of the genuine twisted group is multiplicative; descent through the abelianization computes the image of the zero-wedge lift.

**Theorem 1.5 (The exact relative signed obstruction of the rectangle vanishes iff the twisted involution moment vanishes).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangle_omega_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangle_omega_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The observation relation cancels the two actual product lists against a reference row concentrated at the first input label. The ordinary abelianization projection forces the wedge correction to vanish, so no split-extension assumption is needed.

**Theorem 1.6 (The actual four face marginals of the rectangle have a signed integer lift exactly when its twisted moment vanishes).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_rectangle_signed_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_rectangle_signed_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the previously proved complete actual signed four-face criterion, with explicit common totals and conjugacy pushforward equalities.

**Theorem 1.7 (The commuting involution midpoint gives a real nonnegative joint law with all four prescribed observations).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangle_real_feasible`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangle_real_feasible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two diagonal products repeat and the off-diagonal products repeat, in both orders. The half rectangle produces one unit at each of the two word values.

**Theorem 1.8 (The identical actual four marginal target cannot have a nonnegative integer joint law).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_rectangle_no_nonnegative`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_rectangle_no_nonnegative` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cast a hypothesized positive integer table to a real law and use the exact rectangle parameterization. The forward word imposes a half-integer cell, contradicting integral mass.

**Theorem 1.9 (Eligible involution rectangles are genuine nonnegative semigroup holes relative to the full signed observation lattice).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_involution_hole`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_involution_hole` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same target has a real nonnegative law and a signed integer law but no nonnegative integer law. The three claims concern the literal group-product readouts, not a relaxed lattice.

**Theorem 1.10 (Complete relative-lattice hole classification for distinct unit input pairs).**

Lean statement: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.exact_two_unit_hole`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.exact_two_unit_hole` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With arbitrary integer output tables, endpoint laws are positive integral and cannot give holes. Every interior case is forced to a commuting involution midpoint, and the actual signed criterion is exactly twisted moment zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_involution_hole`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_rectangle_no_nonnegative`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.actual_rectangle_signed_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.both_integral_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.exact_two_unit_hole`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.interior_word_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.projection_U`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangleLaw_of_marginals`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangle_omega_zero_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/DegreeTwoOrderHoles.rectangle_real_feasible`
- Dependency: [D5/S3/Combinatorics/Probability/TwistedOrderCompletion](TwistedOrderCompletion.md)
