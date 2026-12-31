# Glampe equation (10): exact symbolic torsion-ratio multipliers

## Abstract

Exact symbolic all-multiplier classification of the three nonunit gibonacci torsion-ratio branches.

Lean4.35 direct kernel check passed, standard three axioms only. The complete written symbolic classification is separate. This module targets the actual gibonacci recurrence via Mathlib LinearRecurrence, the same supplier as the protected specialized GlampeSixPeriodMultipliers. The new verified scope is arbitrary integer seeds and all three torsion-ratio scaling branches; it proves the exact finite iff and all-k symbolic congruence classifier on all three nonunit torsion-ratio families. The unit-modulus and non-torsion classification remains written-level in this dossier.

**Definition 1.1 (recurrence).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.recurrence`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.recurrence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual order-two Mathlib LinearRecurrence over integers, with ascending coefficients s,r.

**Definition 1.2 (gib).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual equation (9) recurrence with integer seeds a,b.

**Theorem 1.3 (gib_zero).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal zero-index seed.

**Theorem 1.4 (gib_one).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_one`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal one-index seed.

**Theorem 1.5 (gib_step).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_step`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal recurrence step at every natural index.

**Definition 1.6 (Admits).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.Admits`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.Admits` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual equation (10) existential for one fixed parity bit per degree and one fixed coefficient per degree.

**Theorem 1.7 (gib_shift_lift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_shift_lift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_shift_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Propagation of scaling at two initial indices to every index.

**Theorem 1.8 (gib_shift_mul).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_shift_mul`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_shift_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Iterated scaling by M along a step L.

**Theorem 1.9 (gib_even_nonzero).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_even_nonzero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_even_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero even-index entry among the first four terms under nonzero r and seed.

**Theorem 1.10 (gib_odd_nonzero).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_odd_nonzero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_odd_nonzero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A nonzero odd-index entry among the first four terms under nonzero r,s and seed.

**Definition 1.11 (MonomialPattern).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.MonomialPattern`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.MonomialPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The two parity monomials with coefficients equal up to a fixed sign.

**Theorem 1.12 (monomialPattern_admits).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_admits`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_admits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The allowed parity monomial pattern supplies an actual Eq(10) mask and coefficient vector.

**Theorem 1.13 (admits_monomial_of_scaling).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_monomial_of_scaling`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_monomial_of_scaling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual scaling plus infinitely many distinct powers forces each parity polynomial to be a monomial.

**Theorem 1.14 (admits_iff_monomial_of_scaling).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_iff_monomial_of_scaling`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_iff_monomial_of_scaling` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact equivalence for literal equation (10) with monomial coefficients on the scaling family.

**Theorem 1.15 (torsion_three_half_shift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_three_half_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_three_half_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact half-period identity for r²=C, independent of root approximation.

**Theorem 1.16 (torsion_four_half_shift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_four_half_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_four_half_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact half-period identity for r²=2C.

**Theorem 1.17 (torsion_six_half_shift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_six_half_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_six_half_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact half-period identity for r²=3C.

**Theorem 1.18 (torsion_three_shift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_three_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_three_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual six-index recurrence scaling by C³.

**Theorem 1.19 (torsion_four_shift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_four_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_four_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual eight-index recurrence scaling by C⁴.

**Theorem 1.20 (torsion_six_shift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_six_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_six_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual twelve-index recurrence scaling by C⁶.

**Definition 1.21 (FinitePattern).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.FinitePattern`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.FinitePattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exact finite parity monomial criterion on residues smaller than L.

**Theorem 1.22 (monomialPattern_iff_finitePattern).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_iff_finitePattern`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_iff_finitePattern` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual recurrence scaling reduces the all-index parity monomial condition to finitely many residues, and conversely.

**Theorem 1.23 (admits_torsion_three_iff_finite).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_three_iff_finite`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_three_iff_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual nonunit r²=C recurrence Eq(10) iff the six-residue monomial criterion, for all seeds not both zero and any characteristic-zero field.

**Theorem 1.24 (admits_torsion_four_iff_finite).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_four_iff_finite`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_four_iff_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual nonunit r²=2C recurrence Eq(10) iff the eight-residue criterion.

**Theorem 1.25 (admits_torsion_six_iff_finite).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_six_iff_finite`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_six_iff_finite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual nonunit r²=3C recurrence Eq(10) iff the twelve-residue criterion.

**Theorem 1.26 (finite_power_fixed).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.finite_power_fixed`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.finite_power_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite-image nonnegative orbit under a positive-coefficient power of degree at least two has every positive input fixed; proof via finite residues and strict monotonicity or antitonicity.

**Theorem 1.27 (equal_positive_of_power_fixed).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.equal_positive_of_power_fixed`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.equal_positive_of_power_fixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Two positive fixed points of the same degree-at-least-two positive scalar power map coincide.

**Definition 1.28 (sqNorm).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Rational squared amplitude divided by the exact integer scale to the index power.

**Theorem 1.29 (sqNorm_nonneg).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_nonneg`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squared normalized amplitude is nonnegative.

**Theorem 1.30 (sqNorm_pos).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_pos`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonzero recorded recurrence value has positive normalized square.

**Theorem 1.31 (sqNorm_period).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The true q-scaling recurrence makes the normalized square exactly periodic modulo 2q.

**Theorem 1.32 (sqNorm_power).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_power`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_power` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual parity monomial with opposite or equal scalar signs gives a single positive-square power law.

**Theorem 1.33 (sqNorm_positive_equal_of_monomial).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_positive_equal_of_monomial`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_positive_equal_of_monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All nonzero normalized squares coincide for a nonzero scalar polynomial multiplier on a scaling family.

**Theorem 1.34 (norm_cross).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.norm_cross`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.norm_cross` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equality of two normalized squares cross-multiplies to an exact integer identity.

**Theorem 1.35 (gib_two).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_two`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal second recurrence value for s=-C.

**Theorem 1.36 (gib_three).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_three`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal third recurrence value for s=-C.

**Theorem 1.37 (unequal_nonunit_norm_four_six).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.unequal_nonunit_norm_four_six`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.unequal_nonunit_norm_four_six` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal nonzero normalized squares are impossible on every nonzero-seed ratio-two or ratio-three carrier.

**Theorem 1.38 (equal_nonunit_norm_three_seed_rays).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.equal_nonunit_norm_three_seed_rays`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.equal_nonunit_norm_three_seed_rays` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the ratio-one carrier, equal nonzero normalized squares force one of exactly three exceptional seed rays.

**Theorem 1.39 (zero_iff_mod_of_shift).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_iff_mod_of_shift`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_iff_mod_of_shift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero support of a scaling sequence is precisely the modular support of its finite representatives.

**Theorem 1.40 (zero_torsion_three_iff).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_three_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_three_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero initial first seed gives exact zero indices divisible by three.

**Theorem 1.41 (zero_torsion_four_iff).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_four_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_four_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero initial first seed gives exact zero indices divisible by four.

**Theorem 1.42 (gib_four).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_four`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal fourth recurrence value for s=-C.

**Theorem 1.43 (gib_five).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_five`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal fifth recurrence value for s=-C.

**Theorem 1.44 (zero_torsion_six_iff).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_six_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_six_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero initial first seed gives exact zero indices divisible by six.

**Theorem 1.45 (monomialPattern_rat_of_field).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_rat_of_field`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_rat_of_field` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any allowed monomial pattern over a characteristic-zero field descends to rational coefficients via nonzero witnesses from each parity.

**Theorem 1.46 (monomialPattern_field_of_rat).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_field_of_rat`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_field_of_rat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rational coefficient pattern transports to an arbitrary characteristic-zero field.

**Theorem 1.47 (admits_one).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_one`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The identity multiplier always exists.

**Theorem 1.48 (admits_of_zero_target).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_of_zero_target`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_of_zero_target` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An identically zero multiplier subsequence admits the zero polynomial.

**Theorem 1.49 (admits_torsion_four_symbolic).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_four_symbolic`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_four_symbolic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete symbolic all-k classification on r²=2C, C≥2: k=1 or zero initial first seed and four divides k.

**Theorem 1.50 (admits_torsion_six_symbolic).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_six_symbolic`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_six_symbolic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete symbolic all-k classification on r²=3C, C≥2: k=1 or zero initial first seed and six divides k.

**Definition 1.51 (normThree).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Signed rational normalization of the actual ratio-one recurrence by r^n.

**Theorem 1.52 (normThree_zero).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

First normalized seed.

**Theorem 1.53 (normThree_one).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_one`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Second normalized seed.

**Theorem 1.54 (normThree_step).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_step`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalized rational recurrence is the period-six subtraction recurrence.

**Theorem 1.55 (normThree_half).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_half`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_half` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact three-step sign reversal.

**Theorem 1.56 (normThree_mod).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_mod`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_mod` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact period-six normalized readout.

**Definition 1.57 (hexValue).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexValue`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexValue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Closed formula for the six residue values of the normalized recurrence.

**Theorem 1.58 (normThree_hexValue).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_hexValue`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_hexValue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual normalized recurrence equals the closed six-value formula.

**Theorem 1.59 (normThree_monomial_iff).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_monomial_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_monomial_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Removing the nonzero signed scale preserves the exact two-parity monomial condition.

**Theorem 1.60 (hexValue_scale).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexValue_scale`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexValue_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The closed six-value formula scales homogeneously in its initial pair.

**Definition 1.61 (HexPattern).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.HexPattern`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.HexPattern` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Two-parity monomial property for the literal six-value formula.

**Theorem 1.62 (hexPattern_scale).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_scale`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Nonzero seed scaling preserves the existence of a pattern, with explicitly adjusted coefficients.

**Theorem 1.63 (monomialPattern_three_iff_hex).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_three_iff_hex`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_three_iff_hex` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual ratio-one recurrence monomial condition iff the closed normalized hex pattern.

**Theorem 1.64 (hexPattern_zero_one).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_zero_one`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_zero_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact congruence classification for normalized seed (0,1): odd k or three divides k.

**Theorem 1.65 (hexPattern_one_zero).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_one_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_one_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact congruence classification for normalized seed (1,0): k≡1 mod6.

**Theorem 1.66 (hexPattern_one_one).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_one_one`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_one_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact congruence classification for normalized seed (1,1): k≡1 mod6.

**Theorem 1.67 (hexPattern_seed_zero_left).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_zero_left`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_zero_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale-invariant first seed zero classification.

**Theorem 1.68 (hexPattern_seed_zero_right).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_zero_right`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_zero_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale-invariant second seed zero classification.

**Theorem 1.69 (hexPattern_seed_equal).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_equal`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_equal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Scale-invariant normalized equal-seed classification.

**Theorem 1.70 (admits_torsion_three_symbolic).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_three_symbolic`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_three_symbolic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete symbolic all-k classification on r²=C≥2: k=1; or a=0 and odd k or 3|k; or nonzero a and b=0 or b=ra, with k≡1 mod6.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.Admits`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.FinitePattern`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.HexPattern`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.MonomialPattern`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_iff_monomial_of_scaling`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_monomial_of_scaling`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_of_zero_target`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_one`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_four_iff_finite`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_four_symbolic`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_six_iff_finite`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_six_symbolic`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_three_iff_finite`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.admits_torsion_three_symbolic`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.equal_nonunit_norm_three_seed_rays`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.equal_positive_of_power_fixed`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.finite_power_fixed`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_even_nonzero`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_five`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_four`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_odd_nonzero`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_one`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_shift_lift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_shift_mul`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_step`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_three`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_two`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.gib_zero`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_one_one`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_one_zero`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_scale`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_equal`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_zero_left`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_seed_zero_right`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexPattern_zero_one`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexValue`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.hexValue_scale`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_admits`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_field_of_rat`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_iff_finitePattern`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_rat_of_field`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.monomialPattern_three_iff_hex`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_half`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_hexValue`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_mod`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_monomial_iff`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_one`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_step`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.normThree_zero`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.norm_cross`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.recurrence`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_nonneg`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_period`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_pos`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_positive_equal_of_monomial`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.sqNorm_power`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_four_half_shift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_four_shift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_six_half_shift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_six_shift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_three_half_shift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.torsion_three_shift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.unequal_nonunit_norm_four_six`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_iff_mod_of_shift`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_four_iff`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_six_iff`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers.zero_torsion_three_iff`
