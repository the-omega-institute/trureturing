# South-pole convergence rates

## Abstract

Sharp norm rates for normalized spherical height descent through step size two.

**Definition 1.1 (Shifted height).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRates.height`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightRates.height` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The shifted height of x relative to p is h = 1 + ⟨p,x⟩.

**Definition 1.2 (Height update denominator).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRates.stepDenom`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightRates.stepDenom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The denominator D is √(1 + η²h(2 − h)).

**Definition 1.3 (Height update numerator).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRates.stepNumer`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightRates.stepNumer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The numerator B is 1 − h + ηh(2 − h).

**Theorem 1.4 (Exact height update).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRates.height_step`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRates.height_step` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x and any real η, D ≥ 1 and the shifted height after one step is 1 − B/D.

**Theorem 1.5 (Squared norm error from shifted height).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRates.norm_sq_eq_twice_height`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRates.norm_sq_eq_twice_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x, the squared norm of x + p is twice the shifted height.

**Theorem 1.6 (Sharp norm rates and finite-arrival persistence).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRates.south_convergence_rates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRates.south_convergence_rates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be a unit height axis, let x₀ be a unit start distinct from p, and take 0 < η ≤ 2. Write xₙ for the n-th iterate of the normalized step and eₙ = ‖xₙ + p‖. If some xₖ equals −p, every subsequent iterate equals −p by the fixed-point characterization step_fixed_iff.

If no iterate equals −p, then eₙ₊₁/eₙ tends to |1 − η| throughout this interval. For 0 < η < 2 with η ≠ 1 this gives the ordinary linear contraction factor. At η = 1 the sharper cubic ratio eₙ₊₁/eₙ³ tends to 1/2. At η = 2 the ordinary ratio tends to 1, while n eₙ² tends to 1/6.

Unit norm is preserved by step_geometry, and tendsto_south gives convergence to −p. Thus hₙ = eₙ²/2 tends to zero and is positive on nonlanding orbits. Rationalizing the scalar height update yields the ratio limits. At η = 2 the exact height drop divided by hₙ² tends to 12, and hₙ₊₁/hₙ tends to 1. The reciprocal-height increment therefore tends to 12. Telescoping and Cesàro averaging give n hₙ tending to 1/12, yielding the stated norm constant.

## References

- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRates.height`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRates.height_step`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRates.norm_sq_eq_twice_height`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRates.south_convergence_rates`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRates.stepDenom`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRates.stepNumer`
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightBasin](SphericalHeightBasin.md)
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightRetraction](SphericalHeightRetraction.md)
