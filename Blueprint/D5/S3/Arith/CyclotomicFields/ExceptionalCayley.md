# Exceptional three-adic Cayley powers and gap centers

## Abstract

Exceptional three-adic Cayley powers and gap centers

**Theorem 1.1 (The raw cube tower remembers exactly the initial jump).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.rawTower_threshold`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.rawTower_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cubing the literal integer pair for one plus the formal quadratic generator first produces odd coefficient three plus the Cayley coefficient. Every further raw cube adds exactly one three-adic digit. The divisibility statement includes saturation and needs no choice of a modular representative.

**Theorem 1.2 (Primitive gap centers retain exactly the coefficient congruences).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_center_isometry`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_center_isometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Cross multiplication extracts the coefficient difference times factors that are units modulo three. The resulting isometry holds at every prime-power precision. Finite unlabelled orbit fibers and arithmetic realization in an ideal class group are separate steps.

**Theorem 1.3 (Two exceptional coefficients have different primitive center digits).**

Lean statement: `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_gap_digit_fixture`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_gap_digit_fixture` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Coefficients six and fifteen have the same valuation-one unit square class and equal initial jump depth, yet the corresponding centers differ modulo twenty-seven.

## References

- Truth anchor: `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_center_isometry`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.primitive_gap_digit_fixture`
- Truth anchor: `D5/S3/Arith/CyclotomicFields/ExceptionalCayley.rawTower_threshold`
