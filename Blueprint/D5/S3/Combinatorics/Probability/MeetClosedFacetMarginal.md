# Finite-poset zeta coordinates, principal thresholds, and actual observer visibility

## Abstract

Exact signed facet marginals on meet-closed sparse supports

**Theorem 1.1 (Every finite-poset upper zeta table has an additive-group preimage).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.zeta_unzeta`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.zeta_unzeta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The strict-upper recursive inverse computes each table entry by subtracting all already-computed entries strictly above it. No division, characteristic assumption, or positivity constraint is used.

**Theorem 1.2 (Upper zeta coordinates determine the signed table uniquely).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.unzeta_zeta`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.unzeta_zeta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Well-founded induction from the upper part of the finite poset proves zeta injectivity. The strict-upper recursion is thus a two-sided inverse, and zetaEquiv is an additive equivalence.

**Theorem 1.3 (Nonempty meet-closed upward thresholds have a least support key).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.exists_principal_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.exists_principal_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The feasible set is finite and meet-closed, so its infimum belongs to it. Upward closure within the support makes the feasible threshold exactly the upper set of that least support point.

**Theorem 1.4 (Empty keys force zero and repeated keys are the complete group-valued compatibility constraints).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.keyRead_exists_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.keyRead_exists_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonempty observation key reads one zeta coordinate, whereas an absent key reads zero. Compatible values choose one zeta coordinate per key, with unseen coordinates free, and the exact inverse yields a signed table.

**Theorem 1.5 (Every sparse product-face threshold reads exactly its support key).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.threshold_eq_keyRead`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.threshold_eq_keyRead` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a meet-closed support, a face upper threshold either has no feasible point or is principal at its least feasible support key. Its group-valued threshold sum is therefore exactly one support zeta coordinate or zero.

**Theorem 1.6 (Literal anchored face marginals have exactly the sparse threshold zeta values).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_face_zeta`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_face_zeta` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend the sparse table by zero to the full Cartesian carrier. Reorder the finite sums in the imported actual pushforward marginal. At thresholds compatible with the outside anchor, its zeta value is the sparse support face threshold sum; otherwise it is zero.

**Theorem 1.7 (Actual face marginals agree exactly when all support threshold moments agree).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_face_eq_iff_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_face_eq_iff_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extract each face threshold by choosing the outside anchor as threshold; conversely recover full marginal zeta agreement from all such values and the known zero outside thresholds. Zeta injectivity proves literal marginal equality.

**Theorem 1.8 (An arbitrary actual face menu identifies exactly its visible support keys).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_menu_eq_iff_visible_key`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_menu_eq_iff_visible_key` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonempty thresholds across every face of the menu read support zeta coordinates; empty thresholds always read zero. Equality of all actual anchored face marginals is therefore equivalent to equality precisely at the visible support keys.

**Theorem 1.9 (Complete simultaneous compatibility of the supplied sparse threshold family).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.threshold_menu_exists_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.threshold_menu_exists_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For thresholds on all supplied faces, impossible keys must carry zero and identical keys must agree. These conditions suffice for an additive-group signed table on the support by choosing the prescribed zeta coordinates and inverting the finite-poset transform. Positivity is not asserted.

**Theorem 1.10 (Actual positive-horizon face observations identify precisely the visible sparse zeta coordinates).**

Lean statement: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_observation_menu_eq_iff_visible_key`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_observation_menu_eq_iff_visible_key` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Extend the nonnegative support laws by zero; the imported anchored face observer theorem equates actual positive-horizon singleton-labelled observations and their literal face marginals. Combining with exact sparse key visibility gives the stated observer equality criterion.

## References

- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_face_eq_iff_threshold`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_face_zeta`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_menu_eq_iff_visible_key`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.actual_observation_menu_eq_iff_visible_key`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.exists_principal_threshold`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.keyRead_exists_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.threshold_eq_keyRead`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.threshold_menu_exists_iff`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.unzeta_zeta`
- Truth anchor: `D5/S3/Combinatorics/Probability/MeetClosedFacetMarginal.zeta_unzeta`
- Dependency: [D5/S3/Combinatorics/Probability/AnchoredFacetMarginal](AnchoredFacetMarginal.md)
