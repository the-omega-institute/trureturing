# Rigidity on the short projective arc

## Abstract

Equality in the short projective triangle pins a unit vector up to sign.

**Theorem 1.1 (Equality in the angle sum).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ArcRigidity.eq_or_eq_neg_pinArc_of_projectiveAngle_add`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ArcRigidity.eq_or_eq_neg_pinArc_of_projectiveAngle_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take orthonormal e,f and let q(t) = cos(t)e + sin(t)f. Suppose 0 < δ < π/2 and unit z has projective angles from e and to q(δ) that add to δ. If t is the projective angle from e to z, then z equals q(t) or −q(t). Choosing the sign with nonnegative overlap with e reduces the equality to the ordinary short arc, where the overlap with q(δ) fixes the remaining component.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/ProjectiveArc/ArcRigidity.eq_or_eq_neg_pinArc_of_projectiveAngle_add`
- Dependency: [D5/S3/Geometry/UnitQuaternions/ProjectiveArc/PositiveWeightComparison](PositiveWeightComparison.md)
