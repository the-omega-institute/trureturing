# Bala A135594: SecantDifferential

## Abstract

Actual A135594 SecantDifferential identity.

Polynomial differentiation of formal secant and cosine factors is proved by an exact opposed Leibniz identity. The resulting evaluated sequence is the actual protected A000364 secant recurrence at every index. The half-difference D squared minus identity is an integral linear Hasse-derivative operator. This is a structural bridge, not an assumed analytic Taylor approximation. All endpoints passed direct Lean4.35 checking with standard three axioms.

**Definition 1.1 (P).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.P`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.P` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integer polynomial ring.

**Definition 1.2 (plusD).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plusD`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plusD` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Secant-factor derivative operator.

**Definition 1.3 (minusD).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.minusD`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.minusD` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cosine-factor opposed derivative operator.

**Definition 1.4 (plainD).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Derivative of a product with canceling factors.

**Definition 1.5 (secPoly).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secPoly`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secPoly` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Iterated secant derivative polynomial.

**Definition 1.6 (cosPoly).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Iterated cosine derivative polynomial.

**Theorem 1.7 (plainD_pair).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_pair`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact opposed product Leibniz rule.

**Theorem 1.8 (plainD_nat_mul).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_nat_mul`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_nat_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Derivative operator commutes with natural constant factors.

**Theorem 1.9 (plainD_sum).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_sum`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Derivative operator distributes over finite sums.

**Definition 1.10 (secCosConv).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Binomial convolution of the opposed derivative polynomials.

**Theorem 1.11 (secCosConv_step).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_step`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Pascal recurrence and the opposed derivative identity.

**Theorem 1.12 (secCosConv_zero).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_zero`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All positive-degree convolution entries vanish.

**Theorem 1.13 (cosPoly_even_odd).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_even_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_even_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Explicit even and odd cosine derivative polynomials.

**Definition 1.14 (secEven).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secEven`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secEven` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluation at zero of the even secant derivative polynomials.

**Theorem 1.15 (cosPoly_eval_zero_even).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_eval_zero_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_eval_zero_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Even cosine derivatives evaluate to alternating unit signs.

**Theorem 1.16 (cosPoly_eval_zero_odd).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_eval_zero_odd`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_eval_zero_odd` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Odd cosine derivatives evaluate to zero.

**Theorem 1.17 (secCosConv_eval_even).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_eval_even`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_eval_even` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact even-index convolution reindexing at zero.

**Theorem 1.18 (secEven_recurrence).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secEven_recurrence`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secEven_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluated secant derivative polynomial obeys the actual integer recurrence.

**Theorem 1.19 (actual_secant_differential).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.actual_secant_differential`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.actual_secant_differential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The polynomial-differential sequence equals the protected secant sequence at all indices.

**Definition 1.20 (D).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The actual secant operator as an integer linear endomorphism.

**Definition 1.21 (T).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.T`

*Formalization.* `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.T` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Integral Hasse-derivative operator over every commutative ring.

**Theorem 1.22 (T_apply).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.T_apply`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.T_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Explicit polynomial formula for the integral operator.

**Theorem 1.23 (D_pow_secPoly).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D_pow_secPoly`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D_pow_secPoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Powers of the secant endomorphism equal the derivative polynomials.

**Theorem 1.24 (derivative_two).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.derivative_two`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.derivative_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Hasse derivative supplies half the ordinary second derivative integrally.

**Theorem 1.25 (D_square_sub_one).**

Lean statement: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D_square_sub_one`

*Proof.* Machine-checked in Lean as `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D_square_sub_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exact endomorphism identity D squared minus identity equals twice the integral operator.

## References

- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D_pow_secPoly`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.D_square_sub_one`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.P`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.T`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.T_apply`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.actual_secant_differential`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_eval_zero_even`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_eval_zero_odd`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.cosPoly_even_odd`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.derivative_two`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.minusD`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_nat_mul`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_pair`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plainD_sum`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.plusD`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_eval_even`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_step`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secCosConv_zero`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secEven`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secEven_recurrence`
- Truth anchor: `D5/S1/Recurrence/Periodic/BalaA135594/SecantDifferential.secPoly`
- Dependency: [D5/S1/Recurrence/Periodic/SecantNumberPurePeriodRefutation](../SecantNumberPurePeriodRefutation.md)
