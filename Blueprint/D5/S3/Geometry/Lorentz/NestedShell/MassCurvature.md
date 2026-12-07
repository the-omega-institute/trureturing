# Directional curvature of the Israel mass

## Abstract

How does the exterior mass respond to a compensated redistribution among shells?

**Definition 1.1 (One shell).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.junction`

*Formalization.* `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.junction` (`✓ std3`).

*Citation.* J. Frauendiener and C. Klein (1995). *On crossing dust shells*. DOI: [10.1063/1.530987](https://doi.org/10.1063/1.530987). URL: <https://pure.mpg.de/rest/items/item_153136/component/file_153135/content>.

*Commentary.*

At fixed areal radius R the ordinary positive square-root jump sends interior mass x to x + μ√(1−2x/R) − μ²/(2R). Geometric units set G and c to one.

**Definition 1.2 (Exterior mass).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.exterior`

*Formalization.* `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.exterior` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The central mass is fixed. At shell i the proper mass varies as μᵢ + t uᵢ. Applying each jump from the center outward gives the exterior Schwarzschild mass as a function of t.

**Definition 1.3 (Outgoing root).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.gap`

*Formalization.* `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.gap` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Scale the outgoing lapse by √R. With an incoming value q at the preceding shell, the outward step is √(Rᵢ−Rᵢ₋₁+q²) − (μᵢ+t uᵢ)/√Rᵢ. The proof recovers the original exterior mass as (R−q²)/2.

**Theorem 1.4 (Strict second variation).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.exterior_curvature`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.exterior_curvature` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a nonempty finite stack with positive strictly increasing radii, nonnegative first interior radicand and positive outgoing roots from shell two onward at the reference point, the second derivative of the exterior mass is nonpositive in every proper-mass direction. It vanishes exactly when every proper-mass rate is zero. In this direction every affine proper mass and the full exterior mass curve are constant. A radial gap d>0 contributes d(q′)²/(d+q²)^(3/2) to the second derivative of the outgoing root. If a later shell cancels the first-order mass response, an earlier nonzero direction still contributes through this positive term. The first outgoing root may have either sign. A single shell has curvature −u²/R. Ordinary untrapped static shells give the physical application. If two shells share a radius and their proper masses vary oppositely, their combined outgoing root is constant on the ordinary branch. The positive-root assumption from layer two is sharp for this real square-root model. As a written check, take central mass 0, radii (1,2), proper masses (1,√2(1−z)) and rates (1,0). At t=0 the roots are q₁=0 and q₂=z. The second root along the path is √(1+t²)−(1−z), so M″(0)=−z. A zero final root therefore gives zero curvature in a nonzero direction, and a negative one gives positive curvature. At arbitrary depth write uᵢ=qᵢ′, dᵢ=Rᵢ₊₁−Rᵢ and hᵢ₊₁=√(dᵢ+qᵢ²). In −M″ the coefficient of uᵢ² for i<N is (dᵢ/hᵢ₊₁³)qₙ times the product of qₖ₋₁/hₖ for k=i+2 through N, where qₙ denotes the last root. The coefficient of uₙ² is one. Successive proper-mass rates select these speeds independently, with diagonal factors −1/√Rᵢ. Reading the coefficients from the outside inward shows that all are positive exactly when q₂ through qₙ are positive. These sign examples concern the real recursion on Rᵢ>0 and R₁−2c≥0. Static support, quantum evolution and Ramsey readout require separate physical input.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.exterior`
- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.exterior_curvature`
- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.gap`
- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/MassCurvature.junction`
