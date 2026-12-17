# Sharp radial Ward tide kernel enclosures

## Abstract

Radial Ward tide kernels have sharp exterior endpoint enclosures.

**Theorem 1.1 (The incoming sign changes at twice the radius).**

Lean statement: `D5/S3/Geometry/Lorentz/RadialWardTide.radial_ward_tide_enclosure`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/RadialWardTide.radial_ward_tide_enclosure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive observer radius and positive separation along the null coordinates, the early tide uses the negative of a positive magnitude. The late kernel factors into a strictly positive rational function times twice the radius minus the separation. Its sign and unique zero follow for every positive separation.

The early magnitude strictly decreases at every positive separation. The late kernel strictly decreases through its zero from the left. For finite or nonnegative integrable weights, the interval endpoints bound the weighted response. Each bound is attained exactly when positive-weight separations concentrate at the corresponding endpoint, almost everywhere in the integral form.

A positive observer radius keeps the rational denominators nonzero and the sign boundary in the positive-separation domain. The interval for late enclosures ends no later than that boundary.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/RadialWardTide.radial_ward_tide_enclosure`
