# Glampe equation (10): reciprocal root classification

## Abstract

Actual reciprocal-root gibonacci polynomial multipliers.

The literal recurrence and exact Eq10 admit a complete iff when the ordered characteristic-zero coefficient field contains distinct reciprocal roots, one squared root exceeds one, and the seed is nongeometric. Necessity isolates the two extremal bases; sufficiency proves exact Dickson coefficient scaling and a single parity sign. The field-extension and automatic root-existence adapter is not claimed by this module. Direct Lean4.35 verified all endpoints, standard three axioms only.

**Theorem 1.1 (extreme_leading_isolated).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.extreme_leading_isolated`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.extreme_leading_isolated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Unique leading exponential base in the finite binomial panel.

**Theorem 1.2 (reciprocal_trailing_isolated).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_trailing_isolated`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_trailing_isolated` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reciprocal roots give a unique trailing exponential base via inversion.

**Theorem 1.3 (reciprocal_power_panel_necessary).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_power_panel_necessary`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_power_panel_necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both extremal coefficients force equality of the two powers of Binet weights.

**Theorem 1.4 (actual_reciprocal_multiplier_necessary).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_necessary`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Actual Eq10 necessarily has equal Binet weights to the power k minus one.

**Definition 1.5 (Dickson).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.Dickson`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.Dickson` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Exact Dickson polynomials in one variable with a freely chosen product parameter.

**Theorem 1.6 (dickson_eval).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_eval`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_eval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Dickson evaluation recovers the sum of two powers.

**Theorem 1.7 (dickson_coeff_zero_high).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_zero_high`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_zero_high` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All coefficients above the degree bound vanish.

**Theorem 1.8 (dickson_coeff_zero_parity).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_zero_parity`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_zero_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coefficients of the wrong degree parity vanish.

**Theorem 1.9 (dickson_coeff_scale).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_scale`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Parameter scaling multiplies each exact coefficient by the appropriate half-degree difference power.

**Theorem 1.10 (dickson_eval_panel).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_eval_panel`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_eval_panel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact finite panel evaluation of the coefficients.

**Theorem 1.11 (reciprocal_power_mask).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_power_mask`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_power_mask` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A sign product is encoded by one bit of parity per monomial.

**Theorem 1.12 (actual_reciprocal_multiplier_sufficient).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_sufficient`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_sufficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Dickson identity constructs the actual Eq10 parity multiplier when Binet weights have equal powers.

**Theorem 1.13 (actual_reciprocal_multiplier_iff_of_roots).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_iff_of_roots`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_iff_of_roots` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete actual nongeometric reciprocal multiplier iff for distinct real ordered roots in the coefficient field, with precisely the seed ray and odd-zero-seed conditions.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.Dickson`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_iff_of_roots`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_necessary`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.actual_reciprocal_multiplier_sufficient`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_scale`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_zero_high`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_coeff_zero_parity`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_eval`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.dickson_eval_panel`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.extreme_leading_isolated`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_power_mask`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_power_panel_necessary`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeReciprocalMultipliers.reciprocal_trailing_isolated`
- Dependency: [D5/S1/Recurrence/Glampe/GlampeNonTorsionMultipliers](GlampeNonTorsionMultipliers.md)
