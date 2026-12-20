# Original-sphere bound and equality

## Abstract

This is the eighth-power case of the point-count and equality conclusions of Khandhawit Conjecture 4.3 through the four unweighted zonal identities. The input may include repeated points and points at the center.

The source problem is Khandhawit Conjecture 4.3 at p = 4.

**Theorem 1.1 (eighth power sphere rigidity).**

Lean statement: `D5/S3/Geometry/Distances/KhandhawitEighthPower/SphereRigidity.eighth_power_sphere_rigidity`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Distances/KhandhawitEighthPower/SphereRigidity.eighth_power_sphere_rigidity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For dimension at least two, a constant eighth-power distance sum on a sphere of positive radius with at least one off-center point forces at least d(d+3)/2 off-center indices. If the total index count equals that number, all points have common positive radius, their unit directions are injective, and all four unweighted zonal moments vanish for every unit test direction. The remaining spherical-design conclusion requires identification with normalized round moments.

## References

- Truth anchor: `D5/S3/Geometry/Distances/KhandhawitEighthPower/SphereRigidity.eighth_power_sphere_rigidity`
- Dependency: [D5/S3/Geometry/Distances/KhandhawitEighthPower/HarmonicExtraction](HarmonicExtraction.md)
