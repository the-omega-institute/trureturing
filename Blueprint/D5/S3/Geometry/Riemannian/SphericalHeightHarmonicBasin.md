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

**Theorem 1.4 (Convergence and persistence at the south pole).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.south_basin`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.south_basin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x with x distinct from p and 0 ≤ c < N, the orbit converges in norm to −p. Its angular radius decreases at every positive radius less than π. Joint continuity of the radial update in step size and radius forces the limiting radius to be fixed at step size two. Strict descent at every interior radius therefore gives limit zero. Every arrival at −p persists under the remaining steps.

**Theorem 1.5 (One-step landing latitude).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landing_iff_reversal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landing_iff_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A unit orbit at positive angular radius reaches −p on the next step precisely when its current radius equals arccos(1/ηₙ). The inner interval maps to positive radii, and the increasing outer branch has a unique zero.

**Definition 1.6 (Backward outer composition).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landingRadius`

*Formalization.* `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landingRadius` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A landing with zero steps remaining has radius zero. With k + 1 steps remaining, take the outer inverse at the current step size of the landing radius for k steps remaining at the next time.

**Theorem 1.7 (Exact first arrival).**

Lean statement: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.first_south_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.first_south_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit p and x, first arrival at index k is equivalent to the initial radius being the backward outer composition of length k. The reversing interval has increasing endpoints along the schedule, and a positive orbit that enters it stays positive inside the successive intervals. Every step before a finite first arrival thus belongs to the outer interval, where the inverse is unique.

## References

- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.first_south_iff`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landingRadius`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.landing_iff_reversal`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.orbit`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.south_basin`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.stepSize`
- Truth anchor: `D5/S3/Geometry/Riemannian/SphericalHeightHarmonicBasin.time`
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightBasin](SphericalHeightBasin.md)
- Dependency: [D5/S3/Geometry/Riemannian/SphericalHeightRetraction](SphericalHeightRetraction.md)
