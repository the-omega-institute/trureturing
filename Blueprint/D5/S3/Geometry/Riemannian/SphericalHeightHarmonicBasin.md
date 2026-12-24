# Basin and first arrival for harmonic spherical height descent

## Abstract

South-pole convergence and exceptional latitudes for harmonic spherical height steps.

**Definition 1.1 (Offset time).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The offset time at index n is Tₙ = n + N.

**Definition 1.2 (Harmonic step size).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The step size at time n is ηₙ = 2 − c/Tₙ. For 0 ≤ c < N these step sizes lie in (1, 2], are nondecreasing, and tend to 2.

**Definition 1.3 (Scheduled normalized orbit).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.orbit`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.orbit` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Start at x and apply the normalized spherical height step at ηₙ to obtain the iterate at index n + 1.

**Theorem 1.4 (Positive offset time).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ c < N, every offset time Tₙ is positive.

**Theorem 1.5 (Divergence of the offset time).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real offset N, Tₙ tends to positive infinity.

**Theorem 1.6 (Step size bounds).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ c < N, each step size belongs to (1,2].

**Theorem 1.7 (Limit of the step schedule).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize_tendsto`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize_tendsto` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real c and N, the step size tends to two.

**Theorem 1.8 (Unit norm along the scheduled orbit).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.unit_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.unit_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A unit initial point has unit norm at every iterate for any height axis and real schedule parameters.

**Theorem 1.9 (Angular recurrence along the scheduled orbit).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.radius_orbit_succ`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.radius_orbit_succ` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x and 0 ≤ c < N, the next radius is the fixed-step radial update at the current ηₙ.

**Theorem 1.10 (Squared chordal error in terms of radius).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.error_sq`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.error_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x at angular radius r, the squared norm of x + p is 2 − 2 cos r.

**Theorem 1.11 (Convergence and persistence at the south pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.south_basin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.south_basin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x and 0 ≤ c < N, the orbit converges in norm to −p if and only if x ≠ p. At x = p, the fixed-step pole law gives the constant orbit at p, and uniqueness of limits excludes convergence to the distinct pole −p. For x ≠ p, the angular radius lies below π and decreases whenever it is positive. Joint continuity of the radial update in step size and radius forces the limiting radius to be fixed at step size two, so strict descent at interior radii gives limit zero. For every unit start under the same assumptions, a hit xₖ = −p at any index k implies xₖ₊ₘ = −p for every natural m.

**Theorem 1.12 (Contraction in the reversing interval).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.inner_step_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.inner_step_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For 0 ≤ c < N and positive r below the reversal radius at index n, the next radius is positive and strictly less than (ηₙ − 1)r.

**Theorem 1.13 (Forward invariance of the scheduled reversing intervals).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.inner_orbit`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.inner_orbit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x and 0 ≤ c < N, an orbit inside the open reversing interval at index m stays inside each corresponding open interval at every index m + n.

**Theorem 1.14 (One-step landing latitude).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landing_iff_reversal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landing_iff_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p and x be unit vectors and let 0 ≤ c < N. At any natural index n with scheduled iterate xₙ ≠ −p, the next iterate satisfies xₙ₊₁ = −p if and only if the angular radius of xₙ equals arccos(1/ηₙ), where ηₙ = 2 − c/(n + N). A radius in the open reversing interval stays positive after the step. The radial update on the outer interval [arccos(1/ηₙ), π] is strictly increasing and vanishes at its left endpoint.

**Definition 1.15 (Backward outer composition).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landingRadius`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landingRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A landing with zero steps remaining has radius zero. With k + 1 steps remaining, take the outer inverse at the current step size of the landing radius for k steps remaining at the next time.

**Theorem 1.16 (Exact first arrival).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.first_south_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.first_south_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let p and x be unit vectors and let 0 ≤ c < N. For any natural index k, the scheduled orbit satisfies xₖ = −p and xⱼ ≠ −p for every natural j < k if and only if the initial radius equals landingRadius(c, N, k, 0). For k = 0 the landing radius is zero and there are no earlier indices. The reversal radii arccos(1/ηₙ) are nondecreasing in n. When c = 0, each ηₙ is 2 and each reversal radius is π/3. An orbit entering an open reversing interval stays at positive radius, so each iterate before a first hit lies in its time-indexed outer interval [arccos(1/ηₙ), π], where the inverse is unique. Conversely, the backward composition gives a positive radius in the outer interval at every earlier index and radius zero at index k.

## References

- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.error_sq`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.first_south_iff`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.inner_orbit`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.inner_step_bound`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landingRadius`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landing_iff_reversal`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.orbit`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.radius_orbit_succ`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.south_basin`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize_mem`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize_tendsto`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time_pos`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time_tendsto`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.unit_orbit`
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightBasin](SphericalHeightBasin.md)
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightRetraction](SphericalHeightRetraction.md)
