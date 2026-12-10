# South-pole convergence rates

## Abstract

Sharp norm rates for normalized spherical height descent through step size two.

**Theorem 1.1 (Sharp norm rates and finite-arrival persistence).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightRates.south_convergence_rates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightRates.south_convergence_rates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p be a unit height axis, let x₀ be a unit start distinct from p, and take 0 < η ≤ 2. Write xₙ for the n-th iterate of the normalized step and eₙ = ‖xₙ + p‖. If some xₖ equals −p, every subsequent iterate equals −p by the fixed-point characterization step_fixed_iff.

If no iterate equals −p, then eₙ₊₁/eₙ tends to |1 − η| throughout this interval. For 0 < η < 2 with η ≠ 1 this gives the ordinary linear contraction factor. At η = 1 the sharper cubic ratio eₙ₊₁/eₙ³ tends to 1/2. At η = 2 the ordinary ratio tends to 1, while n eₙ² tends to 1/6.

Unit norm is preserved by step_geometry, and tendsto_south gives convergence to −p. Thus hₙ = eₙ²/2 tends to zero and is positive on nonlanding orbits. Rationalizing the scalar height update yields the ratio limits. At η = 2 the exact height drop divided by hₙ² tends to 12, and hₙ₊₁/hₙ tends to 1. The reciprocal-height increment therefore tends to 12. Telescoping and Cesàro averaging give n hₙ tending to 1/12, yielding the stated norm constant.

## References

- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightRates.south_convergence_rates`
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightBasin](SphericalHeightBasin.md)
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightRetraction](SphericalHeightRetraction.md)
