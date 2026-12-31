# Fixed-divisor anchor progression

## Abstract

One coprime anchor protects every newly gained fixed divisor of an integer-valued rational polynomial along a signed linear trajectory.

**Theorem 1.1 (Dimension-bounded eventual cycles).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.eventual_cycle_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.eventual_cycle_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A finite-dimensional endomorphism over a field on a finite module has a positive cycle length valid at every state index at least its dimension, without requiring an invertible transition.

**Theorem 1.2 (Periodic progression).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.cycle_multiples`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.cycle_multiples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any index at least the dimension, one positive step gives equal states for every nonnegative multiple.

**Theorem 1.3 (Exact fixed-content cancellation).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.gcd_content_cancel`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.gcd_content_cancel` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If a is coprime to g and d divides g, replacing a polynomial value d*q with q preserves its gcd with a.

**Theorem 1.4 (One common anchor progression).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.simultaneous_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.simultaneous_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given a positive coprime anchor and a local progression preserving each of its prime divisibility tests, a finite product of local steps protects all anchor primes simultaneously.

**Definition 1.5 (Integral iterated forward difference).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.iterDiff`

*Formalization.* `D5/S3/Arith/Divisors/FixedDivisorAnchor.iterDiff` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The zeroth forward difference is the sequence itself; at successor depth, first replace the sequence by its consecutive differences.

**Theorem 1.6 (Finite content test by differences).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.finite_content_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.finite_content_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If differences of order D+1 vanish identically, divisibility of an integer sequence at indices zero through D is equivalent to divisibility at every natural index.

**Theorem 1.7 (Signed state readout modulo a prime).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.signed_local_period`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.signed_local_period` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite linear state with a signed integer observation over a prime modulus, dimension-bounded eventual periodicity preserves prime divisibility of the integer absolute values.

**Theorem 1.8 (Uniform state anchor).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.signed_state_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.signed_state_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single anchor for signed integer observations with finite linear representations of a common dimension modulo all anchor primes admits one coprime progression.

**Theorem 1.9 (Actual integral matrix trajectory).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_trajectory_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_trajectory_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a signed coordinate of an integral matrix power applied to a vector, every coprime anchor at index at least the matrix dimension admits a progression avoiding every prime of the anchor modulus, including primes of singular transitions.

**Theorem 1.10 (Actual trajectory content cancellation).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_trajectory_content`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_trajectory_content` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each fixed content dividing the coprime anchor polynomial value and every factorization at any progression index, the gcd before and after division is exactly equal.

**Theorem 1.11 (Polynomial shift degree descent).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.shift_sub_degree`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.shift_sub_degree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over the rationals, if P has degree at most D+1 then P(X+1)-P has natural degree at most D, including the zero and constant cases.

**Theorem 1.12 (Actual polynomial difference vanishing).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.polynomial_iterDiff_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.polynomial_iterDiff_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A signed integer-valued rational polynomial of natural degree at most D has every forward difference of order D+1 equal to zero.

**Theorem 1.13 (Exact finite fixed-divisor criterion).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.polynomial_fixed_divisor_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.polynomial_fixed_divisor_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an actual integer-valued rational polynomial, a signed divisor divides all evaluations exactly when it divides the first natural-degree-plus-one evaluations.

**Definition 1.14 (Canonical finite content).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.finiteContent`

*Formalization.* `D5/S3/Arith/Divisors/FixedDivisorAnchor.finiteContent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The nonnegative gcd of absolute polynomial evaluations from zero through its natural degree.

**Theorem 1.15 (Greatest fixed divisor identity).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.finiteContent_dvd_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.finiteContent_dvd_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An arbitrary natural divisor divides the canonical finite content exactly when it divides all absolute polynomial evaluations.

**Theorem 1.16 (Primitive signed polynomial quotient).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.primitive_polynomial_quotient`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.primitive_polynomial_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonzero zeroth evaluation, canonical positive content yields an explicit scalar-normalized rational polynomial with integral evaluations and no fixed divisor greater than one.

**Theorem 1.17 (Full arithmetic fixed-divisor reduction).**

Lean statement: `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_polynomial_primitive_anchor`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_polynomial_primitive_anchor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a coprime nonzero polynomial value and actual integral coordinate trajectory at index no less than dimension, there is a positive common step, positive content and explicit affine-composed normalized rational polynomial. Its signed integer values have no fixed divisor greater than one, and gcds with the original trajectory agree exactly on every progression index. The analytical positive-density sieve in Mastrostefano--Sanna is outside this native theorem.

## References

- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.cycle_multiples`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.eventual_cycle_finrank`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.finiteContent`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.finiteContent_dvd_iff`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.finite_content_iff`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.gcd_content_cancel`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.iterDiff`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_polynomial_primitive_anchor`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_trajectory_anchor`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.matrix_trajectory_content`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.polynomial_fixed_divisor_iff`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.polynomial_iterDiff_zero`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.primitive_polynomial_quotient`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.shift_sub_degree`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.signed_local_period`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.signed_state_anchor`
- Truth anchor: `D5/S3/Arith/Divisors/FixedDivisorAnchor.simultaneous_anchor`
