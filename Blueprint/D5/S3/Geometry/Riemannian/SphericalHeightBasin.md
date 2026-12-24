# Forward basins of the normalized spherical height step

## Abstract

Exact angular dynamics and forward convergence for normalized spherical height descent.

**Definition 1.1 (Turning angle).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.turning`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.turning` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a real step size η and signed angle r, A(r) = arctan(η sin r).

**Definition 1.2 (Unsigned radial update).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The unsigned update is G(r) = |r − A(r)|.

**Definition 1.3 (Signed meridian coordinates).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.meridian`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.meridian` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For vectors p and u and real r, the meridian point is −cos(r)p + sin(r)u.

**Definition 1.4 (Angular distance to the south pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The radius of x is arccos(−⟨p,x⟩).

**Definition 1.5 (Reversal boundary).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.reversalRadius`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.reversalRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For η > 1 the reversing interval ends at arccos(1/η).

**Theorem 1.6 (Radius zero at the south pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_eq_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_eq_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x, the radius is zero exactly when x = −p.

**Theorem 1.7 (Radius below π away from the north pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_lt_pi_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_lt_pi_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x, the radius is strictly below π exactly when x differs from p.

**Theorem 1.8 (Exact signed meridian update).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.step_meridian`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.step_meridian` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For orthogonal unit p and u and all real η and r, the frozen normalized step sends the meridian point at r to the meridian point at r − A(r). The frozen norm formula gives the normalization factor √(1 + (η sin r)²), and the sine and cosine subtraction formulas give both coefficients. The angular recursion appears for scale-invariant losses in Graldi–Orvieto–Koloskova, arXiv:2611.29579v1, Proposition 2.2. Appendix D, Proposition D.1 analyzes that recursion for a linear spherical objective under its small-step hypotheses.

**Theorem 1.9 (One-step angular recurrence).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_step`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x and any η ≥ 0, applying the normalized step sends the radius r to G(r).

**Theorem 1.10 (Strict radial descent through step size two).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep_lt_self`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep_lt_self` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < η ≤ 2 and 0 < r < π, the turn is positive and strictly less than 2r by the sine and arctangent bounds. Hence G(r) < r.

**Theorem 1.11 (Bounds on the reversal radius).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.reversalRadius_bounds`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.reversalRadius_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When η > 1, the reversal radius r₀ is strictly between zero and π/2.

**Theorem 1.12 (Turn at the reversal endpoint).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.turning_at_reversal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.turning_at_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When η > 1, A(r₀) = r₀, so a step at the reversal radius has zero signed remainder.

**Theorem 1.13 (Radial update on the reversing interval).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep_inner`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep_inner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When η > 1 and 0 < r < r₀, the next radius is A(r) − r and lies in (0,r₀).

**Theorem 1.14 (Norm convergence to the south pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.tendsto_south`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.tendsto_south` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 < η ≤ 2, every unit start other than the north pole converges to −p in the ambient norm. The distance of a unit iterate to −p equals √(2 − 2 cos r), which tends to zero.

**Definition 1.15 (Outer branch).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The outer branch is H(r) = r − A(r).

**Theorem 1.16 (Radial update on the outer interval).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep_eq_radial`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep_eq_radial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When η > 1 and r lies in [r₀,π], the next radius equals H(r).

**Theorem 1.17 (Increasing bijection on the outer interval).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep_bijective`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep_bijective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For η > 1, H is strictly increasing on [r₀,π] and maps that interval bijectively onto [0,π]. Its derivative is 1 − η cos r/(1 + (η sin r)²), positive on the interior because cos r < 1/η. Continuity and the endpoint values give surjectivity.

**Definition 1.18 (Inverse-branch arrival latitudes).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.arrivalRadius`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.arrivalRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Set b₀ = 0 and recursively take bₖ₊₁ to be the inverse image of bₖ under H on [r₀,π]. Mathlib's invFunOn specifies this inverse on the image.

**Theorem 1.19 (Exceptional latitudes increase to the north pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.arrivalRadius_increases`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.arrivalRadius_increases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For η > 1 the sequence b is strictly increasing and tends to π. Its terms are below π, and the positive turn on the outer interval gives bₖ < bₖ₊₁. Continuity makes its limit a fixed point of H. The limit is positive, so the only possible limit is π.

**Theorem 1.20 (Exact entry time and forward invariance).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.first_inner_entry`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.first_inner_entry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For η > 1, starting in (bₖ,bₖ₊₁) gives radius strictly above r₀ at every time n < k and radius in (0,r₀) at every time k+n. This follows by mapping each outer band to its predecessor and then applying inner invariance.

**Theorem 1.21 (Exact first arrival at the actual south pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.first_south_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.first_south_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x with x distinct from p and η > 1, the first iterate equal to −p has index k exactly when the initial radius is bₖ. The radius is zero exactly at −p and the scalar recurrence holds along the full vector orbit.

**Definition 1.22 (Radius of the critical latitude).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.criticalRadius`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightBasin.criticalRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The critical radius is q = arccos(−criticalHeight η).

**Theorem 1.23 (Turning angle at the critical latitude).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.criticalRadius_data`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.criticalRadius_data` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For orthogonal unit vectors p and u and η > 2, the critical two-cycle gives 0 < q and 2q < r₀, with A(q) = 2q. Both cycle points have radius q, so the radial update fixes q. The positive turn places q in the reversing interval, where the fixed radius gives A(q) = 2q.

**Theorem 1.24 (Complete supercritical basin classification).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.supercritical_basin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightBasin.supercritical_basin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For η > 2 and unit p,x with x distinct from p, either the initial radius is bₖ and first arrival at −p is exactly k, or it lies in (bₖ,bₖ₊₁). In the latter case the theorem constructs the initial orthogonal unit direction, certifies first entry at k and subsequent confinement, establishes radial convergence to q and gives the two parity limits with transverse sign (−1)ᵏ. The two polar starts are covered by the frozen fixed-point theorem.

Boumal–Absil–Cartis, arXiv:1605.08101v2, Theorem 5 proves approximate stationarity under the fixed-step retraction assumptions there. The exact scalar dynamics and basin classification here follow independently from the frozen step and the displayed real-variable argument.

## References

- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.arrivalRadius`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.arrivalRadius_increases`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.criticalRadius`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.criticalRadius_data`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.first_inner_entry`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.first_south_iff`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.meridian`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep_bijective`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.outerStep_eq_radial`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep_inner`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radialStep_lt_self`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_eq_zero_iff`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_lt_pi_iff`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.radius_step`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.reversalRadius`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.reversalRadius_bounds`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.step_meridian`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.supercritical_basin`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.tendsto_south`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.turning`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightBasin.turning_at_reversal`
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightRetraction](SphericalHeightRetraction.md)
