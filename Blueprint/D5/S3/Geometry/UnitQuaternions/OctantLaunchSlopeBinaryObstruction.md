# A binary obstruction for the full launch slope

## Abstract

Three native equal-clock mirror pairs obstruct every fixed Boolean encoding of the real launch slope.

**Definition 1.1 (A fixed Boolean encoding of the scalar launch slope).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.claim`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The launch slope is the real quotient of the third coordinate by the second coordinate of the first pivot. The claim asks for a single function from the reals to Bool whose values differ between each eligible schedule and its reflected reverse. The function is fixed across the catalogue and may depend on the full slope.

**Theorem 1.2 (Three conflicting scalar slopes require three values).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.result`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use zero-based child addresses in the frozen order. The schedule (100,333) and its mirror (333,011) require different values at 1/7 and 1. The schedule (200,333) and its mirror (333,211) require different values at 7 and 1. The schedule (100,211) and its mirror (200,011) require different values at 1/7 and 7. The native pivot sums at 011, 100, 200, 211 and 333 are (7,5,1), (5,7,1), (5,1,7), (1,5,7) and (8,8,8).

Lean checks the three memberships in the eligible catalogue and verifies the real quotients. The three pairwise inequalities among Boolean values then give a contradiction. The witness rules out arbitrary Boolean colorings even when the encoder can use every observed scalar slope. The book records the three slope conflicts at https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7400389230.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.claim`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantLaunchSlopeBinaryObstruction.result`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision](OctantLaunchLabelCollision.md)
