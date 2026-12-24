# Sharp long-time rates for harmonic spherical height descent

## Abstract

Exact leading norm rates at, below, and above the harmonic threshold c = 1/2.

**Theorem 1.1 (Three regimes of positive norm error).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicRates.south_convergence_rates`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicRates.south_convergence_rates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x with x distinct from p, 0 ≤ c < N, and norm error eₙ = ‖xₙ + p‖ positive at every index, Tₙ eₙ² tends to (1 − 2c)/6 for c < 1/2. At c = 1/2, Tₙ log(Tₙ) eₙ² tends to 1/6. For c > 1/2, Tₙᶜ eₙ tends to a strictly positive finite real constant. The first regime includes c = 0.

Write hₙ = eₙ²/2, aₙ = ηₙ − 1, and yₙ = 1/eₙ². The exact height formula gives yₙ₊₁ = aₙ⁻² yₙ + βₙ with βₙ tending to 6. With D = √(1 + η²h(2 − h)), B = 1 − h + ηh(2 − h), U = D(D + B), and V = (2 − h)(a − ηh)², the identity D² − B² = hV gives the next height hV/U. The rationalized increments (U − 2)/h and (V − 2a²)/h tend to 15 and −9.

The product P₀ = 1, Pₙ₊₁ = aₙ⁻²Pₙ satisfies Pₙ/Tₙ²ᶜ → K > 0. Its logarithmic correction has summable increments of order Tₙ⁻². The successive differences of yₙ/Pₙ are βₙ/Pₙ₊₁, asymptotic to (6/K)Tₙ⁻²ᶜ. For c below the threshold the comparison primitive is T^(1 − 2c)/(1 − 2c). At the threshold it is log T. The mean value theorem identifies the leading comparison increments in both cases. Above the threshold the differences are summable and eventually positive, so the limit of yₙ/Pₙ is positive.

**Theorem 1.2 (Arbitrarily small positive limiting coefficients).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicRates.exists_small_coefficient`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicRates.exists_small_coefficient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix 1/2 < c < N and orthogonal unit vectors p and u. For every ε > 0 there is a unit start x ≠ p such that ‖xₙ + p‖ > 0 at every natural index n, and there is a real C with 0 < C < ε such that Tₙᶜ‖xₙ + p‖ → C as n → ∞. Here xₙ is the scheduled iterate and Tₙ = n + N. A meridian start with positive radius r₀ below the first reversal latitude stays inside the reversing intervals. The radius contracts by a factor at most aₙ at step n. Since the chordal error is bounded by the radius, the limiting coefficient is at most r₀/√K. Choosing r₀ below ε√K gives the claim.

## References

- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicRates.exists_small_coefficient`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicRates.south_convergence_rates`
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightBasin](SphericalHeightBasin.md)
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin](SphericalHeightHarmonicBasin.md)
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightRates](SphericalHeightRates.md)
