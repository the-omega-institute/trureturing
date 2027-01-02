# Actual shifted binomial Kummer classification

## Abstract

Actual Kummer coefficient bridge, unbounded proper-index padding, and the global two-branch shifted vanishing classification under subgroup negation.

**Definition 1.1 (CarryFree).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.CarryFree`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialKummer.CarryFree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual prefix-remainder absence of carries at every positive base-p scale.

**Theorem 1.2 (carryFree iff nondiv).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_iff_nondiv`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_iff_nondiv` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pinned Kummer valuation proves carry freedom iff actual binomial nondivisibility.

**Theorem 1.3 (digit prefix mod).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.digit_prefix_mod`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.digit_prefix_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact prefix remainder after adjoining one low digit.

**Theorem 1.4 (carryFree cons).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_cons`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_cons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A carry-free low digit pair extends a carry-free magnitude pair.

**Theorem 1.5 (carryFree uncons).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_uncons`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_uncons` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact low-digit and high-pair extraction.

**Theorem 1.6 (signedRep has pair).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_has_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_has_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every signed representation gives literal natural magnitudes without carries.

**Theorem 1.7 (carryFree pair signedRep).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_pair_signedRep`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_pair_signedRep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All natural carry-free magnitudes reconstruct signed representations by well-founded digit extraction.

**Theorem 1.8 (signedRep iff actual choose).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_actual_choose`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_actual_choose` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unconditional equivalence with actual Mathlib binomial coefficients and signed linear magnitude difference.

**Definition 1.9 (ShiftNonzero).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.ShiftNonzero`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialKummer.ShiftNonzero` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal proper shifted index with natural magnitude pair and nonzero actual binomial residue.

**Theorem 1.10 (signedRep iff shift integer).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_shift_integer`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_shift_integer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Bezout normalizes the magnitude pair to an actual integer shifted index.

**Theorem 1.11 (append prefix mod).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.append_prefix_mod`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.append_prefix_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact prefix remainder for block concatenation.

**Theorem 1.12 (carryFree append).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_append`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_append` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Concatenation of independently carry-free blocks is carry-free.

**Theorem 1.13 (allones carryFree).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.allones_carryFree`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.allones_carryFree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every proper split of the all-ones block is carry-free.

**Theorem 1.14 (shift pad).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.shift_pad`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.shift_pad` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive unshifted carry-free block yields arbitrarily late proper shifted nonzero indices.

**Theorem 1.15 (positive period padding).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.positive_period_padding`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.positive_period_padding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A positive power congruent to one constructs the all-ones padding block.

**Theorem 1.16 (minus one positive period).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.minus_one_positive_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.minus_one_positive_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squaring the negative-one power supplies a positive period.

**Theorem 1.17 (signedRep iff unbounded shift).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_unbounded_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_unbounded_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact equivalence between signed representations and unbounded proper shifted nonzero values.

**Theorem 1.18 (shiftNonzero iff actual).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.shiftNonzero_iff_actual`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.shiftNonzero_iff_actual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The magnitude-pair predicate agrees with the direct shifted Mathlib binomial for a proper index.

**Theorem 1.19 (subgroup interior unbounded actual shift).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_interior_unbounded_actual_shift`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_interior_unbounded_actual_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual nondivisibility at arbitrarily late proper shifted indices throughout strict interior.

**Theorem 1.20 (step reflect).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_reflect`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflect a retained digit transition by interchanging the two slopes.

**Theorem 1.21 (reach reflect).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_reflect`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_reflect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite target paths reflect with swapped slopes.

**Theorem 1.22 (step zero loop).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_zero_loop`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_zero_loop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero endpoint loops if the complementary slope is divisible.

**Theorem 1.23 (reach ne zero of dvd).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_ne_zero_of_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_ne_zero_of_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero loop cannot reach the positive target.

**Theorem 1.24 (reach ne upper of dvd).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_ne_upper_of_dvd`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_ne_upper_of_dvd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The reflected upper endpoint cannot reach the target if its slope is divisible.

**Theorem 1.25 (endpoint zero good).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.endpoint_zero_good`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.endpoint_zero_good` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outside its divisibility exception, the zero endpoint enters the good interior.

**Theorem 1.26 (endpoint upper good).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.endpoint_upper_good`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.endpoint_upper_good` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Outside its divisibility exception, the upper endpoint enters the good region by reflection.

**Theorem 1.27 (step avoid zero).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_avoid_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_avoid_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero point has a nonzero successor when zero is the exceptional endpoint.

**Theorem 1.28 (step avoid upper).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_avoid_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_avoid_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A point distinct from the exceptional upper endpoint can avoid it.

**Theorem 1.29 (not dvd upper).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.not_dvd_upper`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.not_dvd_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Bezout coprimality excludes divisibility of the total slope.

**Definition 1.30 (Allowed).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.Allowed`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialKummer.Allowed` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact two-endpoint arithmetic exclusion predicate.

**Theorem 1.31 (allowed successor).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.allowed_successor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.allowed_successor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every allowed point has an allowed retained successor.

**Definition 1.32 (distance).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.distance`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialKummer.distance` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Natural exterior distance from the closed integer core.

**Theorem 1.33 (exterior step distance).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.exterior_step_distance`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.exterior_step_distance` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every exterior retained transition strictly decreases distance to the core.

**Theorem 1.34 (subgroup reach allowed).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_reach_allowed`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_reach_allowed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Well-founded exterior induction completes reachability for all allowed integer states.

**Theorem 1.35 (subgroup reach iff allowed).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_reach_iff_allowed`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_reach_iff_allowed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Global target reachability iff the exact endpoint exclusion condition.

**Theorem 1.36 (subgroup signedRep iff allowed).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_signedRep_iff_allowed`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_signedRep_iff_allowed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Global signed representation classification under the subgroup negative-one hypothesis.

**Definition 1.37 (EventuallyVanishes).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.EventuallyVanishes`

*Formalization.* `D5/S3/Arith/Binomial/ShiftedBinomialKummer.EventuallyVanishes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Literal proper-index eventual divisibility of the actual shifted binomial coefficient.

**Theorem 1.38 (eventual iff not signedRep).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.eventual_iff_not_signedRep`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.eventual_iff_not_signedRep` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact translation of eventual vanishing into absence of signed digit representation.

**Theorem 1.39 (subgroup shifted vanishing iff).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_shifted_vanishing_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_shifted_vanishing_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Full actual shifted-binomial arithmetic two-branch classification under negative-one power congruence; no assumed Lucas or exterior premise.

**Theorem 1.40 (mersenne slopes coprime).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.mersenne_slopes_coprime`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.mersenne_slopes_coprime` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal Mersenne half-slopes are coprime by their exact linear identity.

**Theorem 1.41 (mersenne actual interior vanishing iff).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.mersenne_actual_interior_vanishing_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.mersenne_actual_interior_vanishing_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual eventual shifted binomial divisibility in the Mersenne core iff binary Hamming weight is below the exact target.

**Theorem 1.42 (eventual nat iff).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.eventual_nat_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.eventual_nat_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal eventual proper-index statement is equivalent to eventual divisibility at every sufficiently large natural index.

**Theorem 1.43 (subgroup shifted vanishing nat iff).**

Lean statement: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_shifted_vanishing_nat_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_shifted_vanishing_nat_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact original natural-index eventual shifted binomial vanishing classification under a positive negative-one power congruence.

## References

- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.Allowed`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.CarryFree`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.EventuallyVanishes`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.ShiftNonzero`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.allones_carryFree`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.allowed_successor`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.append_prefix_mod`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_append`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_cons`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_iff_nondiv`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_pair_signedRep`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.carryFree_uncons`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.digit_prefix_mod`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.distance`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.endpoint_upper_good`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.endpoint_zero_good`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.eventual_iff_not_signedRep`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.eventual_nat_iff`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.exterior_step_distance`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.mersenne_actual_interior_vanishing_iff`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.mersenne_slopes_coprime`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.minus_one_positive_period`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.not_dvd_upper`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.positive_period_padding`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_ne_upper_of_dvd`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_ne_zero_of_dvd`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.reach_reflect`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.shiftNonzero_iff_actual`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.shift_pad`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_has_pair`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_actual_choose`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_shift_integer`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.signedRep_iff_unbounded_shift`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_avoid_upper`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_avoid_zero`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_reflect`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.step_zero_loop`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_interior_unbounded_actual_shift`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_reach_allowed`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_reach_iff_allowed`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_shifted_vanishing_iff`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_shifted_vanishing_nat_iff`
- Truth anchor: `D5/S3/Arith/Binomial/ShiftedBinomialKummer.subgroup_signedRep_iff_allowed`
- Dependency: [D5/S3/Arith/Binomial/ShiftedBinomialCore](ShiftedBinomialCore.md)
- Dependency: [D5/S3/Arith/Binomial/ShiftedBinomialMersenne](ShiftedBinomialMersenne.md)
