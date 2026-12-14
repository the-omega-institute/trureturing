# Quaternion lifts of two-axis splitting errors

## Abstract

The Euclidean operator norm of quaternion rotation errors.

**Theorem 1.1 (Exact operator distance).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_rotation_sub`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_rotation_sub` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

For unit lifts p and q, the induced Euclidean operator norm of the difference of their conjugations is twice the imaginary length of the relative lift p̄q. Unit left and right multiplication turn the pointwise difference into a commutator with p̄q. A unit probe perpendicular to its imaginary part attains the bound, including when that imaginary part is zero.

**Theorem 1.2 (The exponential of the cross-product generator).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.exp_generator`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.exp_generator` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

On Euclidean three-space the generator sends x to a × x. Embedding x as a pure quaternion identifies the generator with half the commutator by the embedded axis. The exponential acts by conjugation by the exponential of the pure half-axis.

**Theorem 1.3 (The ordered product error).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

In the operator product the right factor acts first. The lift of the repeated product uses the same multiplication order, and the target uses the sum of the axis vectors. The relative imaginary length gives the exact error for each natural step count.

**Theorem 1.4 (Invariance under reversal).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error_reverse`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

The two step lifts have the same real part. Their real inner products with the target lift also agree because the target's imaginary part lies in the axis span. The quadratic identity for powers of a unit quaternion propagates this agreement to every step count. For unit relative lifts, equal real parts give equal imaginary lengths.

**Theorem 1.5 (Exactness for commuting axes).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.trotter_eq_of_cross_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.trotter_eq_of_cross_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

A zero cross product makes the pure generators commute, so every positive step count yields the target exactly. This includes opposite axes with zero sum.

**Theorem 1.6 (Identity at a full turn).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.exp_generator_full_turn`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.exp_generator_full_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

When the axis length is an integral multiple of two pi, the lift has zero imaginary part and its real part has square one. Its conjugation is the identity.

**Theorem 1.7 (Conjugation of the symmetric product).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.trotter_symmetric_conjugation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.trotter_symmetric_conjugation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

Conjugating each symmetric half-step, full-step, half-step product by the first half-step gives the ordered product. The same conjugation applies to every power.

**Theorem 1.8 (First-order endpoint contribution).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.tendsto_endpoint_conjugation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.tendsto_endpoint_conjugation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

Conjugate the target by the first half-step and subtract the target. The norm divided by the positive step size tends to half the cross-product length times the absolute sinc of half the length of the summed axis. The limit follows by differentiating the relative quaternion at the identity. The sinc uses value one at zero.

**Theorem 1.9 (Sharp first-order limit).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.tendsto_trotter_error`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.tendsto_trotter_error` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

For any two real rotation vectors, multiply the operator norm of the ordered product error by the number of steps. The limit is half the cross-product length times the absolute sinc of half the summed axis length. The symmetric step and the exact summed-axis step agree through second order. The bound on differences of powers makes their contribution vanish at the first-order scale.

**Theorem 1.10 (Zeros of the first coefficient).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.first_coefficient_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.first_coefficient_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

The coefficient vanishes exactly when the cross product is zero or the summed axis length is a positive integral multiple of two pi.

**Theorem 1.11 (Exact full-turn error).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error_full_turn`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error_full_turn` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

At a full turn, take arccos of the real part of the unit step lift. Multiply this half-angle by the step count and take twice the absolute sine to obtain the operator norm error.

**Theorem 1.12 (The scalar part of the step lift).**

Lean statement: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.step_lift_re`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.step_lift_re` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/b856b3028cecb370a4674bdeb23a6f0832712a67/books/quantum-geometry/en/ch09-axes-and-state-addressing.md>.

*Commentary.*

The scalar part is the product of the two half-angle cosines minus the axis dot product times the two normalized half-angle sine factors and the square of half the step size.

## References

- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.exp_generator`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.exp_generator_full_turn`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.first_coefficient_eq_zero_iff`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_rotation_sub`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error_full_turn`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.norm_trotter_error_reverse`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.step_lift_re`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.tendsto_endpoint_conjugation`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.tendsto_trotter_error`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.trotter_eq_of_cross_eq_zero`
- Truth anchor: `D5/S3/Geometry/Rotations/QuaternionOperatorNorm.trotter_symmetric_conjugation`
- Dependency: [D5/S3/Quantum/Analysis/TrotterProduct](../../Quantum/Analysis/TrotterProduct.md)
- Dependency: [D5/S3/Quantum/Dynamics/TwoPulseOrder](../../Quantum/Dynamics/TwoPulseOrder.md)
