# Bala A135594: IntegralTransform

## Abstract

Actual A135594 IntegralTransform identity.

The literal OEIS A135594 binomial-transform numerator is proved exactly equal to two to the index times an integer polynomial-operator evaluation. The proof uses the commuting-operator binomial theorem and the protected A000364 secant identity; no integrality assumption or rounding is required. Exact odd-ring reduction recovers the fully classified normalized residues. All endpoints passed direct Lean4.35 checking with standard three axioms.

**Definition 1.1 (E).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.E`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.E` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer polynomial endomorphism ring.

**Definition 1.2 (balaInteger).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.balaInteger`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.balaInteger` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Actual integer A135594 sequence as the integral endomorphism power evaluated at zero.

**Theorem 1.3 (numerator_operator_binomial).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.numerator_operator_binomial`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.numerator_operator_binomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The literal source numerator equals the binomial power of D squared minus identity.

**Theorem 1.4 (bala_numerator_integral).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_numerator_integral`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_numerator_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The numerator equals two to the index times the integer sequence, proving integrality.

**Theorem 1.5 (bala_integer_source_identity).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_integer_source_identity`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_integer_source_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integral operator sequence equals the original rationally normalized binomial transform.

**Theorem 1.6 (bala_integer_odd_reduction).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_integer_odd_reduction`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_integer_odd_reduction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The exact integer sequence reduces to the previously classified odd residues.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.E`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.balaInteger`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_integer_odd_reduction`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_integer_source_identity`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.bala_numerator_integral`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/IntegralTransform.numerator_operator_binomial`
- Dependency: [D5/S1/Recurrence/Periodic/BalaA135594/OddModes](OddModes.md)
- Dependency: [D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential](SecantDifferential.md)
