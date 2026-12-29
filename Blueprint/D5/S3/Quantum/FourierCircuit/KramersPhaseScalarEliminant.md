# Exact scalar eliminant for finite unit-cubic affine gates

## Abstract

KramersPhaseScalarEliminant

**Theorem 1.1 (Exact single-gate squared phase reduction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.gate_square_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.gate_square_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Squares the real affine residual and folds all exponents using the literal unit cubic equation, preserving the exact complex coefficient identities.

**Theorem 1.2 (Exact finite score quadratic reduction).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_reduction`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual sum of squared real affine residuals evaluates to the reduced quadratic at every unit root of the fixed cubic.

**Theorem 1.3 (Reciprocal-unit conjugate quadratic coefficient).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.coeffW_eq_conj_coeffV`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.coeffW_eq_conj_coeffV` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a unit cubic target the quadratic coefficient equals its conjugate reciprocal-unit product with the linear coefficient.

**Theorem 1.4 (Primitive third-turn quadratic identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_quadratic`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_quadratic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact complex number with real part minus one half and imaginary part sqrt three over two has the third-turn quadratic identity.

**Theorem 1.5 (Exact third-turn cube).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_cube`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_cube` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact third-turn phase has cube one.

**Theorem 1.6 (Exact third-turn unit norm).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact third-turn phase has squared complex norm one.

**Theorem 1.7 (Cubic cycle product identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.cubic_cycle_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.cubic_cycle_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the three linear evaluations under a third-turn phase gives the explicit cubic determinant expression.

**Theorem 1.8 (Real scalar complex coefficient identity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_complex_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_complex_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real scalar eliminant equals the exact complex reduced-polynomial multiplication determinant expression.

**Theorem 1.9 (Scalar eliminant product over three unit phases).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_cycle_product`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_cycle_product` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The real scalar equals the product of all three finite squared scores at the third-turn orbit of any supplied unit cubic root.

**Theorem 1.10 (Exact existence of a unit cubic root).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.unit_cubic_root_exists`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.unit_cubic_root_exists` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cached complex logarithm and exponential supply an exact unit cubic root for any unit complex target; no numerical approximation.

**Theorem 1.11 (Unit cubic third-turn orbit).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.unit_cubic_phase_turns`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.unit_cubic_phase_turns` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both other third-turn choices of a unit cubic root remain unit roots of the same cubic target.

**Theorem 1.12 (Nonnegative finite gate score).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every finite sum of squared real affine residuals is nonnegative.

**Theorem 1.13 (Score zero exactly when all gates vanish).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The finite score vanishes if and only if every real affine residual in the chosen finite family vanishes.

**Theorem 1.14 (Universal scalar eliminant nonnegativity).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_nonneg`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact scalar eliminant is always nonnegative for every finite affine gate family and unit cubic target.

**Theorem 1.15 (Exact common-phase scalar criterion).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Formalizes the generic finite-family phase-elimination component of source Theorem 11.1: scalar zero if and only if a common unit cubic phase annihilates all gates. No assumption on coefficient rank. Physical incident row reconstruction and measure-zero shape theorem are separate.

**Theorem 1.16 (Strict scalar positivity excludes every common phase).**

Lean statement: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_pos_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_pos_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Strict scalar positivity is equivalent to nonexistence of a common unit cubic phase for the complete finite gate family. This does not by itself assert unrestricted MUB6 impossibility.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.coeffW_eq_conj_coeffV`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.cubic_cycle_product`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_complex_identity`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_cycle_product`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_nonneg`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_pos_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.delta_zero_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.gate_square_reduction`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_cube`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_norm`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.omega_quadratic`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_nonneg`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_reduction`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.score_zero_iff`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.unit_cubic_phase_turns`
- Truth anchor: `D5/S3/Quantum/FourierCircuit/KramersPhaseScalarEliminant.unit_cubic_root_exists`
