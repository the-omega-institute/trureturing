# The Hurwitz sixth moment and the rotation permanent

## Abstract

The Hurwitz reference lines give an entrywise formula for an observer-invariant rotation reading.

**Theorem 1.1 (The Hurwitz sixth moment recovers the rotation permanent).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment.sixthMoment_eq_permanent`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment.sixthMoment_eq_permanent` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Even powers count the two signs of each reference line equally. Expanding the coordinate and half-unit contributions gives a homogeneous identity using the unnormalized rotation matrix.

**Theorem 1.2 (The permanent square is an entrywise moment expression).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment.permanent_sq_eq_powerSums`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment.permanent_sq_eq_powerSums` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fourth and sixth entrywise power sums determine the permanent square after accounting for the squared quaternion norm.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment.permanent_sq_eq_powerSums`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/HurwitzObserverMoment.sixthMoment_eq_permanent`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant](HurwitzMirrorDiscriminant.md)
