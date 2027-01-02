# Exact simplex boundary orientation flag coloring

## Abstract

SimplexParityFlagColoring

Actual maximal face-chain labels of a simplex boundary are represented by permutation prefix sets. Cyclic predecessor boundaries prove separation for ordinary cyclic intervals and both parity-corrected prefix shapes. A distinguished-zero-preserving involution changes permutation sign and reverses canonical orbit sign. This yields a conflict-separating half-factorial palette separately for both orientation halves in all even orders at least six and odd orders at least three. The preceding tetrahedral exceptional graph is not included. The literal full side-register quantum marginal rank theorem uses this native coloring and separately proved full trace support and Gram arguments; this module itself formalizes the all-order combinatorial coloring and exact palette cardinality.

**Definition 1.1 (initial).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal initial rank-k subset of the cyclic vertex order.

**Definition 1.2 (shift set).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shiftSet`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shiftSet` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Translate a finite set of cyclic positions by a specified starting index.

**Definition 1.3 (left boundary).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.leftBoundary`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.leftBoundary` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Included positions whose cyclic predecessor is absent.

**Theorem 1.4 (mem shift set).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.mem_shiftSet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.mem_shiftSet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in a cyclic translate is equivalent to predecessor-shifted membership.

**Theorem 1.5 (boundary shift set).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.boundary_shiftSet`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.boundary_shiftSet` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cyclic predecessor boundary commutes with translation.

**Theorem 1.6 (boundary initial).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.boundary_initial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.boundary_initial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonempty proper cyclic initial interval has exactly one predecessor boundary point.

**Theorem 1.7 (shifted interval injective).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_interval_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_interval_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Different cyclic starts give different proper interval sets of the same length.

**Definition 1.8 (skipped pair).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedPair`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Corrected two-element prefix consisting of positions zero and two.

**Definition 1.9 (skipped four).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedFour`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedFour` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Corrected four-element prefix consisting of positions zero, one, two and four.

**Theorem 1.10 (skipped pair boundary).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedPair_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedPair_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The skipped pair has two distinct predecessor boundary points.

**Theorem 1.11 (skipped four boundary).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedFour_boundary`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedFour_boundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The skipped four-element prefix has exactly the two predecessor boundary points zero and four, uniformly for order at least six.

**Theorem 1.12 (shifted skipped pair not interval).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedPair_not_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedPair_not_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No translate of the skipped pair is an ordinary nonempty proper cyclic interval.

**Theorem 1.13 (shifted skipped four not interval).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedFour_not_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedFour_not_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

No translate of the skipped four-set is an ordinary nonempty proper cyclic interval.

**Theorem 1.14 (shifted skipped pair injective).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedPair_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedPair_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct cyclic starts give distinct skipped pairs in order at least six.

**Definition 1.15 (perm prefix).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.permPrefix`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.permPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual prefix SET of a finite permutation, the flag vertex of that rank.

**Definition 1.16 (rotate).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual cyclic permutation rotation by a specified starting position.

**Theorem 1.17 (rotate apply).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The rotated permutation evaluates at the shifted position.

**Theorem 1.18 (perm prefix rotate).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.permPrefix_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.permPrefix_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A rotated actual permutation prefix is the original permutation image of the corresponding cyclic interval.

**Theorem 1.19 (rotation prefix separation).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotation_prefix_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotation_prefix_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct cyclic rotations have distinct proper-prefix sets at every rank.

**Definition 1.20 (canonical).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Rotate actual permutation so distinguished vertex zero is first.

**Theorem 1.21 (canonical first).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_first`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_first` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Canonical representative begins at vertex zero.

**Theorem 1.22 (canonical rotate).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical representative is invariant under cyclic rotations.

**Theorem 1.23 (rotate canonical).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_canonical`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_canonical` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every permutation is recovered from its canonical representative by its original zero-position shift.

**Theorem 1.24 (rotate sign step).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One cyclic rotation step reverses permutation sign at even order.

**Theorem 1.25 (mem image swap).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.mem_image_swap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.mem_image_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Membership in the swap-image of a finite set is tested by the involutive swap.

**Theorem 1.26 (swap initial away).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_initial_away`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_initial_away` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An adjacent position swap leaves every initial prefix except its boundary cut unchanged.

**Definition 1.27 (special).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.special`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.special` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Distinguished vertex zero occupies position one or two in zero-based indexing.

**Definition 1.28 (correct).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Swap positions one and two except when zero lies there, then swap positions three and four instead.

**Theorem 1.29 (special inverse).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.special_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.special_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The correction branch is determined by the inverse position of zero.

**Theorem 1.30 (correct inverse zero).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_inverse_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_inverse_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Correction leaves the actual position of distinguished vertex zero unchanged.

**Theorem 1.31 (correct special).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_special`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_special` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The correction branch is invariant under the correction.

**Theorem 1.32 (correct involutive).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The parity-changing correction is an involution.

**Theorem 1.33 (correct sign).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Correction reverses actual permutation sign.

**Theorem 1.34 (correct canonical sign).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_canonical_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_canonical_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The canonical cyclic orbit signs of a permutation and its corrected partner are opposite.

**Theorem 1.35 (initial two).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual two-element initial set is zero and one.

**Theorem 1.36 (initial four).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual four-element initial set is zero through three.

**Theorem 1.37 (swap two prefix).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_two_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_two_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Swapping positions one and two changes precisely the size-two prefix to the skipped pair.

**Theorem 1.38 (swap four prefix).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_four_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_four_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Swapping positions three and four changes precisely the size-four prefix to the skipped four-set.

**Theorem 1.39 (correct prefix).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact actual prefix formula for both correction branches.

**Theorem 1.40 (one special per parity).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.one_special_per_parity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.one_special_per_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At even order at most one special row in a fixed parity occurs in a cyclic orbit.

**Definition 1.41 (corrected row).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedRow`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedRow` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Keep a row of target sign, otherwise apply the parity correction.

**Definition 1.42 (corrected shape).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedShape`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedShape` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal prefix position set resulting from the target-sign correction.

**Theorem 1.43 (corrected row prefix).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedRow_prefix`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedRow_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual corrected-row prefix is the permutation image of its corrected shape.

**Theorem 1.44 (image rotate).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.image_rotate`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.image_rotate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The image of a set under a cyclically rotated permutation factors through translation.

**Theorem 1.45 (shape two).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rank two precisely ordinary or skipped-pair shape occurs.

**Theorem 1.46 (shape four).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rank four precisely ordinary or skipped-four shape occurs.

**Theorem 1.47 (shape other).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_other`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_other` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All other ranks preserve the original interval shape.

**Theorem 1.48 (units ne neg).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.units_ne_neg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.units_ne_neg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A unit integer sign differs from its negative.

**Theorem 1.49 (signs eq of ne).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.signs_eq_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.signs_eq_of_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two integer unit signs both differing from a fixed unit sign must coincide.

**Theorem 1.50 (corrected orbit prefix separation).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.corrected_orbit_prefix_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.corrected_orbit_prefix_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All distinct corrected rows of the same cyclic order have no common proper-prefix set at any rank.

**Definition 1.51 (chosen orbit member).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.chosenOrbitMember`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.chosenOrbitMember` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose the original or corrected row so the canonical representative has positive sign.

**Definition 1.52 (parity color).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive canonical cyclic representative used as color label.

**Theorem 1.53 (parity color first).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor_first`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor_first` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every chosen color label starts with the distinguished zero vertex.

**Theorem 1.54 (parity color sign).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor_sign`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor_sign` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every chosen color label is a positively oriented permutation.

**Theorem 1.55 (chosen recover).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.chosen_recover`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.chosen_recover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Correcting the selected orbit member back to the original sign recovers exactly the original row.

**Theorem 1.56 (parity color separation).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parity_color_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parity_color_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct same-sign rows assigned the same positive canonical color cannot share any proper prefix.

**Theorem 1.57 (rotate sign same step).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_same_step`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_same_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At odd order one cyclic rotation preserves sign.

**Theorem 1.58 (rotate sign odd).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At odd order every cyclic rotation preserves sign.

**Theorem 1.59 (canonical sign odd).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_sign_odd`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_sign_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At odd order canonical representatives preserve original sign.

**Theorem 1.60 (canonical odd separation).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_odd_separation`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_odd_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Distinct permutations with equal canonical representatives cannot share any proper prefix.

**Definition 1.61 (canonical palette).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.CanonicalPalette`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.CanonicalPalette` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual zero-first permutations of the specified sign.

**Definition 1.62 (canonical palette equiv).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonicalPaletteEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonicalPaletteEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Canonical palette is equivalent to permutations of the remaining vertex set of unchanged sign.

**Definition 1.63 (negative sign equiv).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.negativeSignEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.negativeSignEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A fixed transposition bijects negative and positive permutations of a finite set of size at least two.

**Definition 1.64 (sign complement equiv).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.signComplementEquiv`

*Formalization.* `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.signComplementEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The complement of positive sign is exactly negative sign.

**Theorem 1.65 (positive permutation card).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.positive_permutation_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.positive_permutation_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exactly half of all permutations of a finite vertex set of size at least two have positive sign.

**Theorem 1.66 (canonical palette card).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_palette_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_palette_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Canonical zero-first palette of either sign has exactly half-factorial size.

**Theorem 1.67 (even orientation coloring).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.even_orientation_coloring`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.even_orientation_coloring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual arbitrary even-order (at least six) orientation parity prefix-conflict coloring with exactly the half-factorial available colors.

**Theorem 1.68 (odd orientation coloring).**

Lean statement: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.odd_orientation_coloring`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.odd_orientation_coloring` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual arbitrary odd-order orientation parity prefix-conflict coloring with the same exact half-factorial palette.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.CanonicalPalette`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.boundary_initial`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.boundary_shiftSet`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonicalPaletteEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_first`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_odd_separation`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_palette_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_rotate`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.canonical_sign_odd`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.chosenOrbitMember`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.chosen_recover`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_canonical_sign`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_inverse_zero`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_involutive`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_prefix`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_sign`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correct_special`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedRow`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedRow_prefix`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.correctedShape`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.corrected_orbit_prefix_separation`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.even_orientation_coloring`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.image_rotate`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial_four`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.initial_two`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.leftBoundary`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.mem_image_swap`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.mem_shiftSet`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.negativeSignEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.odd_orientation_coloring`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.one_special_per_parity`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor_first`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parityColor_sign`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.parity_color_separation`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.permPrefix`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.permPrefix_rotate`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.positive_permutation_card`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_apply`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_canonical`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_odd`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_same_step`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotate_sign_step`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.rotation_prefix_separation`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_four`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_other`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shape_two`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shiftSet`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_interval_injective`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedFour_not_interval`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedPair_injective`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.shifted_skippedPair_not_interval`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.signComplementEquiv`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.signs_eq_of_ne`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedFour`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedFour_boundary`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedPair`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.skippedPair_boundary`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.special`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.special_inverse`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_four_prefix`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_initial_away`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.swap_two_prefix`
- Truth anchor: `D5/S3/Combinatorics/Probability/Topology/SimplexParityFlagColoring.units_ne_neg`
