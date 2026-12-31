# Glampe equation (10): rational root and repeated root classification

## Abstract

Actual rational and repeated characteristic-root gibonacci recognition.

The integer monic characteristic equation forces rational roots to be integral. Both the repeated-discriminant and the remaining split rational nonunit-root branches are completely recognized without assuming auxiliary roots. All endpoints direct Lean4.35 standard three axioms.

**Theorem 1.1 (rational_root_integral).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_root_integral`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_root_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Any rational root of the actual integer monic quadratic is integral.

**Theorem 1.2 (repeated_root_integer).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.repeated_root_integer`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.repeated_root_integer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Zero discriminant and nonzero r give an actual nonzero integral repeated characteristic root.

**Theorem 1.3 (repeated_discriminant_all_fields_iff).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.repeated_discriminant_all_fields_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.repeated_discriminant_all_fields_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete repeated-root nongeometric branch for actual parameters and all characteristic-zero fields.

**Theorem 1.4 (rational_square_roots_integer).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_square_roots_integer`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_square_roots_integer` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Square nonzero rational discriminant yields two distinct integer roots with Vieta identities.

**Theorem 1.5 (rational_square_nonunit_no_multiplier).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_square_nonunit_no_multiplier`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_square_nonunit_no_multiplier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All remaining square-discriminant actual nongeometric nonunit-root sequences have no nontrivial polynomial multipliers.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_root_integral`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_square_nonunit_no_multiplier`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.rational_square_roots_integer`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.repeated_discriminant_all_fields_iff`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeRationalRootRecognition.repeated_root_integer`
- Dependency: [D5/S1/Recurrence/Glampe/GlampeNonTorsionMultipliers](GlampeNonTorsionMultipliers.md)
- Dependency: [D5/S1/Recurrence/Glampe/GlampeRepeatedRootMultipliers](GlampeRepeatedRootMultipliers.md)
