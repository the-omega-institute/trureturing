# Glampe equation (10): unit-periodic branch

## Abstract

Actual unit-modulus gibonacci recurrences have exact symbolic all-k multiplier classification.

The periodic unit branch supplements the full nonunit torsion classification in GlampeGeneralMultipliers. Uses actual recurrence and Eq(10) declarations, not a surrogate. The direct Lean 4.35 check elaborates this extension in the same stdin module as its kernel-checked supplier; the canonical pipeline checks the separate import.

**Theorem 1.1 (gib_unit_period).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.gib_unit_period`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.gib_unit_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal period six for the actual unit-modulus recurrence r squared equals one, s equals minus one.

**Theorem 1.2 (gib_unit_even).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.gib_unit_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.gib_unit_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact three values on even residue classes.

**Theorem 1.3 (even_pair).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_pair`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Literal input and multiplier output pair according to even residue and k mod3.

**Theorem 1.4 (quadratic_swap).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadratic_swap`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadratic_swap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A quadratic fixes one input and swaps the other two if the fixed input is distinct from both.

**Definition 1.5 (Quad).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.Quad`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.Quad` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A degree-at-most-two polynomial as a coefficient expression.

**Theorem 1.6 (even_quadratic_exists).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_quadratic_exists`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_quadratic_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Constructs actual even-index polynomial witness exactly in the allowed seed and multiplier cases.

**Definition 1.7 (quadCoeffs).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadCoeffs`

*Formalization.* `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadCoeffs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The literal degree-zero, one, two coefficients padded with zeros.

**Theorem 1.8 (quadCoeffs_sum).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadCoeffs_sum`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadCoeffs_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The padded coefficient sum evaluates to the actual quadratic.

**Theorem 1.9 (even_sum_admits).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_sum_admits`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_sum_admits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Even polynomial identity extends to full fixed parity mask for either r=1 or r=-1.

**Theorem 1.10 (unit_periodic_suff).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.unit_periodic_suff`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.unit_periodic_suff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sufficiency of the exact symbolic seed and k conditions for all k at least two.

**Theorem 1.11 (unit_periodic_necessary).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.unit_periodic_necessary`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.unit_periodic_necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Repeated-input contradiction excludes exactly k congruent two mod3 with either exceptional seed relation.

**Theorem 1.12 (admits_unit_periodic_symbolic).**

Lean statement: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.admits_unit_periodic_symbolic`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.admits_unit_periodic_symbolic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complete unit-modulus nonreal branch: admits iff k not congruent two modulo three or both seed obstructions fail; any characteristic-zero field, all nonzero integer seeds.

## References

- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.Quad`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.admits_unit_periodic_symbolic`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_pair`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_quadratic_exists`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.even_sum_admits`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.gib_unit_even`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.gib_unit_period`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadCoeffs`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadCoeffs_sum`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.quadratic_swap`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.unit_periodic_necessary`
- Truth anchor: `D5/S1/Recurrence/Glampe/GlampePeriodicUnitMultipliers.unit_periodic_suff`
- Dependency: [D5/S1/Recurrence/Glampe/GlampeGeneralMultipliers](GlampeGeneralMultipliers.md)
