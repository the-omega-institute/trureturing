# Quadratic unitaries and rational rotation coordinates

## Abstract

How do rational rotation coordinates control integer powers and cyclic differences?

For rational q let Plane(q) have basis 1, J with J² = −q. Write an element c + sJ with rational coordinates Re = c and Im = s. Conjugation sends J to −J, so a unitary has its conjugate as its inverse.

**Theorem 1.1 (The unitary norm).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational q and unitary u in Plane(q), Re(u)² + q Im(u)² = 1.

**Theorem 1.2 (The real part of a quotient).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_re_div`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_re_div` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unitaries u, v in Plane(q), Re(u / v) = Re(u) Re(v) + q Im(u) Im(v). Division multiplies u by the conjugate of v.

**Theorem 1.3 (A bound on real coordinates).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_re_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_re_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If q ≥ 0, every unitary u in Plane(q) satisfies |Re(u)| ≤ 1. The term q Im(u)² is nonnegative in the norm identity.

**Theorem 1.4 (Integrality from the quadratic trace and norm).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.isIntegral_iff_trace_norm`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.isIntegral_iff_trace_norm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A and R be commutative rings with R an A-algebra, and let J² = a + bJ for a, b in R. An element z of this quadratic algebra is integral over A exactly when its trace and norm are both integral over A. Conjugation fixes the scalars from A. The sum and product of z and its conjugate descend through the injective inclusion of R to give the trace and norm. Conversely, z satisfies the monic polynomial X² − trace(z)X + norm(z) over the integral closure of A in R. Transitivity gives integrality over A. For J² = −13/16 + J/2 over ℚ, the element 1/4 + J has trace and norm 1, while twice its real coordinate is the nonintegral rational 1/2. Finite multiplicative order gives integrality over ℤ by a positive power equal to one. The scalar 2 is integral over ℤ and has infinite order in this rational quadratic algebra.

For rational r set q = 1 − r² and let Aᵣ(n) = (r + J)ⁿ in Plane(q) for integer n. The element r + J is unitary because r² + q = 1. Write Rᵣ(n) and Iᵣ(n) for the coordinates of Aᵣ(n).

**Theorem 1.5 (The positive quadratic parameter).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.parameter_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.parameter_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If −1 < r < 1 then 1 − r² > 0, since it is the product (1 − r)(1 + r).

**Theorem 1.6 (The zeroth power).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational r, Aᵣ(0) is the algebra unit 1.

**Theorem 1.7 (The first real coordinate).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational r, Rᵣ(1) = r.

**Theorem 1.8 (The recurrence for integer powers).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_recurrence`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational r and integer n, Rᵣ(n + 2) = 2r Rᵣ(n + 1) − Rᵣ(n). The relation (r + J)² − 2r(r + J) + 1 = 0 holds in Plane(1 − r²).

**Theorem 1.9 (The real coordinate at lag two).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_two`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational r, Rᵣ(2) = 2r² − 1.

**Theorem 1.10 (The real coordinate at lag minus one).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_neg_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_neg_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every rational r, Rᵣ(−1) = r because conjugation preserves the real coordinate.

**Theorem 1.11 (The difference of two lags).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_re_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_re_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For rational r and integers n, m, Rᵣ(n − m) = Rᵣ(n) Rᵣ(m) + (1 − r²) Iᵣ(n) Iᵣ(m). This is the quotient identity for the two powers.

**Theorem 1.12 (The trace of an admissible parameter).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.two_mul_not_integral`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.two_mul_not_integral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Call a rational r admissible when −1 < r < 1 and r avoids −1/2, 0, and 1/2. Then 2r is not integral over ℤ. A rational algebraic integer strictly between −2 and 2 must be −1, 0, or 1.

**Theorem 1.13 (Strict separation at a nonzero lag).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_re_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_re_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For admissible r and every nonzero integer n, |Rᵣ(n)| < 1. Here q > 0. Equality in the norm bound would give Iᵣ(n) = 0 and Aᵣ(n) = ±1, making (r + J)²ⁿ = 1. The trace 2r rules out finite order.

In Plane(3), the element ζ = (1 + J)/2 has order six. For k in ℤ/6ℤ write C(k) and S(k) for the two rational coordinates of ζᵏ. In order from k = 0 through k = 5, the real coordinates are 1, 1/2, −1/2, −1, −1/2, 1/2 and the J-coordinates are 0, 1/2, 1/2, 0, −1/2, −1/2.

**Theorem 1.14 (The cyclic difference formula).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_re_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_re_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all k, h in ℤ/6ℤ, C(k − h) = C(k) C(h) + 3 S(k) S(h). The factor 3 comes from J² = −3.

**Theorem 1.15 (The cyclic real bound).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every k in ℤ/6ℤ, |C(k)| ≤ 1.

**Theorem 1.16 (The identity coordinate).**

Lean statement: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_re_one`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_re_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For k in ℤ/6ℤ, C(k) = 1 if and only if k = 0.

## References

- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_neg_one`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_one`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_re_strict`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_re_sub`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_recurrence`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_two`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.angle_zero`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_bound`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_re_one`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.cyclic_re_sub`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.isIntegral_iff_trace_norm`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.parameter_pos`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_norm`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_re_bound`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.plane_re_div`
- Truth anchor: `D5/S3/Geometry/FixedCarrierGramRank/Rotation.two_mul_not_integral`
