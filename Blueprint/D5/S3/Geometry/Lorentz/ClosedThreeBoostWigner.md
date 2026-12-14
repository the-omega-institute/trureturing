# Closed three-boost Wigner rotation

## Abstract

Signed rotation for a closed path of three planar boosts.

Use full rapidities and the active ordered plane (Z, X) of Chapter 17.3. The forward spin matrix M = tiltedBoost(b, θ) axialBoost(a) acts first by the axial boost of rapidity a and then by the boost of rapidity b tilted from +Z toward +X by θ. The complex phase point z has real part tr M/2 and imaginary part (M₁₀−M₀₁)/2. Its radius is |z| and its principal argument φ is the signed spin-plane half-angle.

TwoBoostWigner.polar gives M = Q rot(φ) with Q positive definite, det Q = 1, tr Q = 2|z|, and |φ| < π/2. Since det Q = 1, the return acts on the left by Q⁻¹, giving Q⁻¹M = (Q⁻¹Q) rot(φ) = rot(φ). The active Lorentz readout doubles the spin-plane angle to the signed physical angle Ω = 2φ. The return rapidity c ≥ 0 satisfies cosh(c/2) = |z| because the positive determinant-one factors Q and Q⁻¹ have the same half-trace.

**Theorem 1.1 (Fixed return rapidity and principal half-angle).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, c, and φ, write C = cosh((P−c)/2) and r = cosh(c/2). There exist real a, b, and θ with a, b, c ≥ 0, a+b+c = P, radius = r, and half-angle φ if and only if c ≥ 0, 2c ≤ P, |φ| < π/2, and r²+C ≤ (C+1)r cos φ. The phase disk at forward sum P−c is intersected with the circle of radius r.

**Theorem 1.2 (Fixed return rapidity and physical angle).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, c, and Ω, use the same C and r. There exist real a, b, and θ with a, b, c ≥ 0, a+b+c = P, radius = r, and physical angle Ω if and only if c ≥ 0, 2c ≤ P, and |Ω| ≤ 2 arccos((r²+C)/((C+1)r)). The cosine threshold lies in (0, 1] on the feasible slice, so the principal arccosine lies in [0, π/2) and bounds |Ω/2|.

**Theorem 1.3 (The strict slice has an exact inverse).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.inverse_slice`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.inverse_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let P, c, φ, a, b, and θ be real, with c ≥ 0, 2c < P, |φ| < π/2, a+b+c = P, and r²+C ≤ (C+1)r cos φ. Put s = P−c, x = r cos φ, y = r sin φ, D = x−y²/(C−x), d = 2 arcosh D, A = (C+D)/2, and B = (C−D)/2. Then B > 0. The phase radius is r and the half-angle is φ if and only if (a,b) is ((s+d)/2,(s−d)/2) in either order, cos θ = (x−A)/B, and sin θ = y/B.

**Theorem 1.4 (The right-tip fiber).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.right_tip_slice`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.right_tip_slice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, c, φ, a, b, and θ with a, b ≥ 0, 2c = P and a+b+c = P, the phase radius is cosh(c/2) and its half-angle is φ if and only if φ = 0 and at least one of a = 0, b = 0, or cos θ = 1 holds. If either input rapidity vanishes, θ is free.

**Theorem 1.5 (Sharp signed interval at total budget).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.total_interval`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.total_interval` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P and Ω, put R = cosh(P/6). There exist real a, b, c, and θ with a, b, c ≥ 0, a+b+c = P, radius = cosh(c/2), and physical angle Ω if and only if P ≥ 0 and |Ω| ≤ 2 arccos((3R²−1)/(2R³)). Every angle in this interval is attained with c = P/3. For positive P, the fixed-return lower cosine decreases up to c = P/3 and increases thereafter on the feasible interval. The endpoint uses the principal arccosine of the lower cosine at c = P/3.

**Theorem 1.6 (Equality at the two signed endpoints).**

Lean statement: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_equality`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_equality` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real P, a, b, c, and θ with a, b, c ≥ 0, a+b+c = P, and radius = cosh(c/2), the physical rotation magnitude |Ω| equals 4 arctan √(tanh(P/4) · tanh(P/12)³) if and only if a = b = c = P/3. At positive budget, attaining the minimum lower cosine forces c = P/3. Equality on that slice puts the phase point on the disk boundary, where D = 1 in the inverse formula, so a = b. At zero budget the three rapidities and the angle vanish.

To convert the arccosine endpoint, set R = cosh(P/6) and k = tanh(P/4) · tanh(P/12)³ for P ≥ 0. The hyperbolic addition and double-angle identities give k = ((R−1)/(R+1))² · (2R+1)/(2R−1). Factoring 2R³ ± (3R²−1) as (R±1)²(2R∓1) gives (3R²−1)/(2R³) = (1−k)/(1+k). This last ratio is cos(2 arctan √k). Since k ≥ 0, the angle 2 arctan √k lies in [0, π), where the principal arccosine recovers it. Doubling once more gives the physical angle magnitude at the endpoints.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.endpoint_equality`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.inverse_slice`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.right_tip_slice`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.signed_slice_interval`
- Truth anchor: `D5/S3/Geometry/Lorentz/ClosedThreeBoostWigner.total_interval`
- Dependency: [D5/S3/Geometry/Lorentz/TwoBoostRapidityBudget](TwoBoostRapidityBudget.md)
