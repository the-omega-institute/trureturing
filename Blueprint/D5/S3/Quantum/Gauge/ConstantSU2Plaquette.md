# Constant SU(2) plaquette readouts

## Abstract

Recovery from three constant SU(2) plaquettes

Let A and B be the positive-edge transports with pure unit quaternion axes u, v and quaternion angles a, b. With these edges the oriented rotor is B⁻¹A⁻¹BA. It is the inverse of the relative lift for pulse areas 2a, 2b because unit-quaternion inversion is conjugation. The pure unit axes have unit imaginary norm by `D5/S3/Quantum/Dynamics/TwoPulseOrder.normSq_im`. The two pulse norms and the scalar of the relative lift are given by `D5/S3/Quantum/Dynamics/TwoPulseOrder.pulse_unit` and `D5/S3/Quantum/Dynamics/TwoPulseOrder.order_geometry`.

Conjugation fixes the scalar part. Writing κ = 1 − (u · v)², the normalized trace deficit is 2κ sin²(a) sin²(b). Halving each edge in turn gives the ordered triple (R, P, Q) of full, first-edge-halved and second-edge-halved deficits. The halved edges use a/2 or b/2 because the coefficients are constant.

**Theorem 1.1 (Joint inverse on positive angles).**

Lean statement: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.inverse_readings`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.inverse_readings` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < a, b < π and κ > 0, set x = R/(2P) − 1, y = R/(2Q) − 1 and D = 2(1 − x²)(1 − y²). The double-angle identity gives x = cos a and y = cos b. Dividing R by D gives κ. On this angle interval the principal arccos recovers a and b in order.

**Theorem 1.2 (Exact positive image).**

Lean statement: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.positive_image`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.positive_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A real triple arises on the positive branch exactly when R, P and Q are positive, −1 < x, y < 1, and R ≤ D. The witness attains the principal angles a = arccos x and b = arccos y with pure unit axes i and √(1 − κ)i + √κ j for κ = R/D. Substitution reproduces each coordinate.

**Theorem 1.3 (Blind locus).**

Lean statement: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.blind_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.blind_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For both angles in [0, π/2], all three deficits vanish exactly when a = 0, b = 0, or κ = 0.

**Theorem 1.4 (Exact short-branch image).**

Lean statement: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.short_image`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.short_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For both angles in [0, π/2], the feasible triples are zero and the triples in the positive image satisfying x ≥ 0 and y ≥ 0.

**Theorem 1.5 (Interior omission fibers).**

Lean statement: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.omission_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.omission_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any positive triple with 0 < x, y < 1 and R < D, each one of R, P and Q can vary over an open interval around its value while the other two stay fixed. Positivity and the strict image inequalities persist by continuity, so every triple in each interval is realized on the short branch. A nonzero change in the omitted reading gives different recovered parameters because those parameters reproduce the whole triple.

**Theorem 1.6 (Conditional stability of the joint inverse).**

Lean statement: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.inverse_stable`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.inverse_stable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take two feasible positive short-branch triples whose larger full deficit is at least ρ > 0. Let ε be the largest absolute coordinate difference. The errors in x and y are each at most (10/ρ)ε, and the error in κ is at most (1/ρ + 40/ρ²)ε. Subtracting the two equations for 2P(1 + x) and then those for 2Q(1 + y) bounds the cosine errors. The sum of absolute partial derivatives of D on the unit square is at most four. In the quotient difference, use the denominator of the triple with the larger full deficit and bound the other triple’s recovered κ by one.

## References

- Truth anchor: `D5/S3/Quantum/Dynamics/TwoPulseOrder.normSq_im`
- Truth anchor: `D5/S3/Quantum/Dynamics/TwoPulseOrder.order_geometry`
- Truth anchor: `D5/S3/Quantum/Dynamics/TwoPulseOrder.pulse_unit`
- Truth anchor: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.blind_iff`
- Truth anchor: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.inverse_readings`
- Truth anchor: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.inverse_stable`
- Truth anchor: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.omission_fibers`
- Truth anchor: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.positive_image`
- Truth anchor: `D5/S3/Quantum/Gauge/ConstantSU2Plaquette.short_image`
- Dependency: [D5/S3/Quantum/Dynamics/TwoPulseOrder](../Dynamics/TwoPulseOrder.md)
