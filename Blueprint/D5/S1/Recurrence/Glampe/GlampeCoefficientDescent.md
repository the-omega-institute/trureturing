# Glampe equation (10): rational descent and field invariance

## Abstract

Coefficient field invariance of actual gibonacci polynomial multipliers.

The exact Eq10 over any characteristic-zero field is equivalent to the rational coefficient version without changing the monomial parity mask. This transfers root-based classification across arbitrary coefficient fields. A rational linear left inverse of the field embedding yields the descent, not an extra rational-coefficient hypothesis. Direct Lean4.35 validation standard three axioms only.

**Theorem 1.1 (admits_rat_of_field).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_rat_of_field`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_rat_of_field` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rational-linear retraction of a characteristic-zero field sends every coefficient of the actual multiplier to a rational coefficient while retaining the exact parity mask.

**Theorem 1.2 (admits_field_of_rat).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_field_of_rat`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_field_of_rat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Rational coefficients lift the literal multiplier to every characteristic-zero field.

**Theorem 1.3 (admits_field_iff_rat).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_field_iff_rat`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_field_iff_rat` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The entire actual Eq10 existence problem is field invariant.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_field_iff_rat`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_field_of_rat`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeCoefficientDescent.admits_rat_of_field`
- Dependency: [D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers](GlampeGeneralMultipliers.md)
