# Closed three-boost Wigner rotation

## Abstract

Signed rotation for a closed path of three planar boosts.

In Chapter 17.3 the positive left polar factor of the forward spin matrix has half-trace equal to the phase radius. The inverse factor acts on the left as the return leg. Write φ for the signed spin-plane half-angle and Ω = 2φ for the physical angle. Return rapidity c is calibrated by radius = cosh(c/2).

**Theorem 1.1 (Rotation after the return).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.return_rotation`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.return_rotation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any real a, b, and θ, let Q be the positive left polar factor of the ordered two-boost product M. Then Q is positive definite, det Q = 1, and tr Q is twice the phase radius. The signed half-angle satisfies |φ| < π/2 and Q⁻¹M is the spin-plane rotation by φ.

**Theorem 1.2 (Fixed return rapidity and principal half-angle).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, c, and φ, write C = cosh((P−c)/2) and r = cosh(c/2). There exist real a, b, and θ with a, b, c ≥ 0, a+b+c = P, radius = r, and half-angle φ if and only if c ≥ 0, 2c ≤ P, |φ| < π/2, and r²+C ≤ (C+1)r cos φ. The phase disk at forward sum P−c is intersected with the circle of radius r.

**Theorem 1.3 (Fixed return rapidity and physical angle).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, c, and Ω, use the same C and r. There exist real a, b, and θ with a, b, c ≥ 0, a+b+c = P, radius = r, and physical angle Ω if and only if c ≥ 0, 2c ≤ P, and |Ω| ≤ 2 arccos((r²+C)/((C+1)r)).

**Theorem 1.4 (The strict slice has an exact inverse).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.inverse_slice`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.inverse_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P, c, φ, a, b, and θ be real, with c ≥ 0, 2c < P, |φ| < π/2, a+b+c = P, and r²+C ≤ (C+1)r cos φ. Put s = P−c, x = r cos φ, y = r sin φ, D = x−y²/(C−x), d = 2 arcosh D, A = (C+D)/2, and B = (C−D)/2. Then B > 0. The phase radius is r and the half-angle is φ if and only if (a,b) is ((s+d)/2,(s−d)/2) in either order, cos θ = (x−A)/B, and sin θ = y/B.

**Theorem 1.5 (The right-tip fiber).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.right_tip_slice`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.right_tip_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, c, φ, a, b, and θ with a, b ≥ 0, 2c = P and a+b+c = P, the phase radius is cosh(c/2) and its half-angle is φ if and only if φ = 0 and at least one of a = 0, b = 0, or cos θ = 1 holds.

**Theorem 1.6 (Sharp signed interval at total budget).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.total_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.total_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P and Ω, put R = cosh(P/6). There exist real a, b, c, and θ with a, b, c ≥ 0, a+b+c = P, radius = cosh(c/2), and physical angle Ω if and only if P ≥ 0 and |Ω| ≤ 2 arccos((3R²−1)/(2R³)). Every angle in this interval is attained with c = P/3. For positive P, the fixed-return lower cosine decreases up to c = P/3 and increases thereafter on the feasible interval.

**Theorem 1.7 (Equality at the two signed endpoints).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_equality`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, a, b, c, and θ with a, b, c ≥ 0, a+b+c = P, and radius = cosh(c/2), the magnitude of the physical rotation equals 2 arccos((3R²−1)/(2R³)) if and only if a = b = c = P/3. At positive budget the strict slice is then at the disk boundary and its inner endpoint is one. At zero budget the three rapidities and the angle vanish.

**Theorem 1.8 (Equivalent quarter-angle expression).**

$$\forall P \in \mathbb{R},\; 0 \le P \Rightarrow 2 \cdot \operatorname{arccos}\left(\frac{3 \cdot \operatorname{cosh}\left(\frac{P}{6}\right)^{2} - 1}{2 \cdot \operatorname{cosh}\left(\frac{P}{6}\right)^{3}}\right) = 4 \cdot \operatorname{arctan}\left(\operatorname{sqrt}\left(\operatorname{tanh}\left(\frac{P}{4}\right) \cdot \operatorname{tanh}\left(\frac{P}{12}\right)^{3}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_arctan` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For P ≥ 0, the endpoint magnitude is also 4 arctan √(tanh(P/4)tanh(P/12)³). The triple-angle hyperbolic identities give the square of the quarter-angle tangent, and the principal arccosine selects the double angle of the nonnegative arctangent.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_arctan`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_equality`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.inverse_slice`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.return_rotation`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.right_tip_slice`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice_interval`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.total_interval`
- Dependency: [D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget](TwoBoostRapidityBudget.md)
