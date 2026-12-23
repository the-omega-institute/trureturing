# Signed Wigner rotation for two planar boosts

## Abstract

The active spin product realizes the full joint image of resultant rapidity and signed Wigner rotation.

When a and b denote boost magnitudes in the physical convention, a, b ≥ 0. The reconstruction and joint image also allow signed real a and b, with θ measured from the first boost axis to the second in the oriented (Z, X) plane.

**Definition 1.1 (Real spin rotation).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.rotation`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.rotation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the real rotation with first column (cos t, sin t) and second column (−sin t, cos t).

**Definition 1.2 (Axial spin boost).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.axialBoost`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.axialBoost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For full rapidity a the diagonal entries are exp(a/2) and exp(−a/2).

**Definition 1.3 (Tilted spin boost).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.tiltedBoost`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.tiltedBoost` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Conjugate the axial boost of full rapidity b by the real rotation through θ/2.

**Definition 1.4 (Ordered boost product).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.product`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.product` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The tilted boost multiplies the axial boost on the left.

**Definition 1.5 (Circle center).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.center`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.center` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A is the product of the hyperbolic cosines of the two half-rapidities.

**Definition 1.6 (Signed circle coefficient).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.amplitude`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.amplitude` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

B is the product of the hyperbolic sines of the two half-rapidities. The circle radius is |B|.

**Definition 1.7 (Spin phase point).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.phasePoint`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.phasePoint` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the complex number with real part A + B cos θ and imaginary part B sin θ.

**Definition 1.8 (Radial coordinate).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.radius`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.radius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the norm of the spin phase point.

**Definition 1.9 (Signed half-angle).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.halfAngle`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.halfAngle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the principal complex argument of the spin phase point.

**Definition 1.10 (Positive factor).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.residual`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.residual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the real product on the right by the rotation through the negative half-angle.

**Definition 1.11 (Product in the Pauli cover).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.spinProduct`

*Formalization.* `D5/S3/Geometry/Lorentz/TwoBoostWigner.spinProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use the calibrated axial boost and y rotation in the same order as in the real product.

**Theorem 1.12 (Physical polar reconstruction).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.polar`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostWigner.polar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John A. Rhodes and Mark D. Semon (2005). *Relativistic velocity space, Wigner rotation and Thomas precession*. URL: <https://arxiv.org/pdf/gr-qc/0501070>.

*Acknowledgement.* Kane O'Donnell and Matt Visser (2011). *Elementary analysis of the special relativistic combination of velocities, Wigner rotation, and Thomas precession*. DOI: [10.1088/0143-0807/32/4/016](https://doi.org/10.1088/0143-0807/32/4/016). URL: <https://arxiv.org/pdf/1102.2001v2>.

*Acknowledgement.* Thomas Berry and Matt Visser (2021). *Lorentz Boosts and Wigner Rotations: Self-Adjoint Complexified Quaternions*. DOI: [10.3390/physics3020024](https://doi.org/10.3390/physics3020024). URL: <https://res.mdpi.com/d_attachment/physics/physics-03-00024/article_deploy/physics-03-00024.pdf>.

*Commentary.*

For all real a, b, θ, half the trace and half the lower-minus-upper off-diagonal difference give the phase coordinates. The real coordinate is at least A − |B| = min(cosh((a − b)/2), cosh((a + b)/2)) ≥ 1. Dividing the coordinates by ρ gives the cosine and sine of φ with |φ| < π/2. Both real boosts are positive definite of determinant one. Their product M has a unique factorization P O(φ) in this principal range with P positive definite, determinant one and trace 2ρ. In the active Pauli action, the product fixes the Y axis and the rotation sends eZ to cos Ω eZ + sin Ω eX, so the signed spatial angle is Ω = 2φ. The rest time is tr(M Mᵀ)/2 = 2ρ² − 1 = cosh a cosh b + sinh a sinh b cos θ. The phase coordinates, forward time formula and polar rotation have literature counterparts in Rhodes and Semon, O’Donnell and Visser, and Berry and Visser, respectively. The reconstruction here verifies them in the stated real Pauli convention.

**Theorem 1.13 (Reversal and calibrated rapidity).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.reversal_and_rapidity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostWigner.reversal_and_rapidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Berry and Matt Visser (2021). *Lorentz Boosts and Wigner Rotations: Self-Adjoint Complexified Quaternions*. DOI: [10.3390/physics3020024](https://doi.org/10.3390/physics3020024). URL: <https://res.mdpi.com/d_attachment/physics/physics-03-00024/article_deploy/physics-03-00024.pdf>.

*Commentary.*

For all real a, b, θ, reversing boost order transposes the real product and conjugates P by the inverse rotation, as in the polar reversal of Berry and Visser. It sends Ω to −Ω and preserves the positive-factor trace and rest time. The unique resultant magnitude is γ = 2 arcosh ρ ≥ 0 with ρ = cosh(γ/2). The time-time entry G = cosh γ equals that of the axial boost of rapidity γ. This calibrates the magnitude within the prescribed plane.

**Theorem 1.14 (Joint circle and all directions).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.joint_image`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostWigner.joint_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* John A. Rhodes and Mark D. Semon (2005). *Relativistic velocity space, Wigner rotation and Thomas precession*. URL: <https://arxiv.org/pdf/gr-qc/0501070>.

*Commentary.*

For all real a and b, (ρ, φ) is attained exactly when ρ > 0, |φ| < π/2 and the squared distance from (ρ cos φ, ρ sin φ) to (A, 0) is B². At B = 0 the phase point is the positive real A, so every θ attains the singleton (A, 0). At B ≠ 0 the principal direction t in (−π, π] has cosine and sine given by the displacement divided by signed B. Every attaining θ is t + 2πn for an integer n. The negative-real seam of this normalized displacement is represented by t = π. For B < 0, writing the phase point with |B| instead uses θ + π in its cosine and sine. The forward circle appears in Rhodes and Semon. The inverse here classifies all signed direction classes for the physical pair (γ, Ω) = (2 arcosh ρ, 2φ).

**Theorem 1.15 (Radial roots at a fixed signed angle).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.signed_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostWigner.signed_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* E. I. Alekseeva (2009). *Hyperbolic triangles of the maximum area with two fixed sides*. URL: <https://arxiv.org/pdf/0911.5319>.

*Acknowledgement.* Kane O'Donnell and Matt Visser (2011). *Elementary analysis of the special relativistic combination of velocities, Wigner rotation, and Thomas precession*. DOI: [10.1088/0143-0807/32/4/016](https://doi.org/10.1088/0143-0807/32/4/016). URL: <https://arxiv.org/pdf/1102.2001v2>.

*Commentary.*

For real a and b with B > 0, the attainable half-angles satisfy |φ| ≤ arcsin(B/A), with Ω = 2φ. At each such φ the positive radial roots are A cos φ ± √(B² − A² sin² φ). They give exactly two distinct resultant rapidities and two directions modulo 2π in the strict interior, and one repeated root and one direction class at either angular endpoint. Their product is A² − B². At tangency cos θ = −B/A, and sin θ = ρ sin φ/B gives the sign and distinguishes the two tangent directions. The paired Lorentz factors G = 2ρ² − 1 satisfy (G+1)(G′+1) = (cosh a + cosh b)² and join at G = cosh a + cosh b − 1. O’Donnell and Visser give the forward angular formula and an equivalent scalar relation. Alekseeva’s unsigned extremum concerns nondegenerate hyperbolic triangles with fixed sides |a| and |b| and included angle π − |t| for principal t with 0 < |t| < π. The signed realizations and their direction classes use the joint inverse above.

**Theorem 1.16 (Signed angles at a fixed radius).**

Lean statement: `D5/S3/Geometry/Lorentz/TwoBoostWigner.radial_fibers`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/TwoBoostWigner.radial_fibers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Kane O'Donnell and Matt Visser (2011). *Elementary analysis of the special relativistic combination of velocities, Wigner rotation, and Thomas precession*. DOI: [10.1088/0143-0807/32/4/016](https://doi.org/10.1088/0143-0807/32/4/016). URL: <https://arxiv.org/pdf/1102.2001v2>.

*Commentary.*

For real a and b with B > 0, the radial interval is [A − B, A + B]. At each interior radius the two distinct half-angles are ±arccos((ρ² + A² − B²)/(2Aρ)). The corresponding signed spatial angles are twice these values. The signs coincide at zero precisely at the collinear endpoints. The opposing class t = π gives ρ = cosh((a − b)/2) and γ = |a − b|. The aligned class t = 0 gives ρ = cosh((a + b)/2) and γ = |a + b|. Equal nonzero rapidities give ρ = 1 and γ = 0 in the opposing direction.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.amplitude`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.axialBoost`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.center`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.halfAngle`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.joint_image`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.phasePoint`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.polar`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.product`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.radial_fibers`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.radius`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.residual`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.reversal_and_rapidity`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.rotation`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.signed_fibers`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.spinProduct`
- Truth anchor: `D5/S3/Geometry/Lorentz/TwoBoostWigner.tiltedBoost`
- Dependency: [D5/S3/Geometry/Lorentz/SL2CLorentzCover4D](SL2CLorentzCover4D.md)
