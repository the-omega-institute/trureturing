# Glampe equation (10): a characteristic root plus or minus one

## Abstract

Actual unit characteristic-root gibonacci polynomial multipliers.

Explicit binomial coefficients and parity masks construct all multipliers in the literal recurrence, for arbitrary nonzero seed and characteristic-zero coefficient fields. The repeated and geometric cases reuse the exact native classifications. All endpoints passed direct Lean4.35 checking with exact supplier sources and standard three axioms.

**Theorem 1.1 (unit_power_mask).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.unit_power_mask`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.unit_power_mask` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact parity encoding of any characteristic root plus or minus one.

**Theorem 1.2 (binet_unit_multiplier).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.binet_unit_multiplier`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.binet_unit_multiplier` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Constructive polynomial identity using the binomial expansion and a single parity bit per monomial.

**Theorem 1.3 (actual_unit_root_all_multipliers).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.actual_unit_root_all_multipliers`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.actual_unit_root_all_multipliers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All positive multipliers for every nonzero integer seed and integer recurrence with characteristic root plus or minus one, including repeated and geometric cases.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.actual_unit_root_all_multipliers`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.binet_unit_multiplier`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampeUnitRootMultipliers.unit_power_mask`
- Dependency: [D5/S1/Recurrence/Glampe/GlampeNonTorsionMultipliers](GlampeNonTorsionMultipliers.md)
- Dependency: [D5/S1/Recurrence/Glampe/GlampeRepeatedRootMultipliers](GlampeRepeatedRootMultipliers.md)
