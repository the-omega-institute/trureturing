# The depth-three octant launch comparison

## Abstract

The ternary launch comparison separates every eligible depth-three octant mirror pair.

Take the vertex sum of each face in the frozen OctantEdgeSumFrame. Each subdivision lists the three corner children followed by the central child. The two intermediate pivots of a schedule are ordered from the first axis to the second. The reflected reverse exchanges the first two coordinates of each pivot and reverses their order.

**Definition 1.1 (An eligible mirror pair with equal launch comparisons).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.claim`

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An eligible schedule has distinct projective pivots and a reflected reverse with a different first pivot ray. Projective equality is tested by the three coordinate cross products. The equality of the outer legs is tested by cross multiplying the squared normalized dot products with the endpoint axes. The claim asks whether some eligible schedule has the same comparison of the third and second launch coordinates as its reflected reverse.

**Theorem 1.2 (The ternary comparison distinguishes every eligible mirror pair).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.result`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Lean reduces the finite search for a collision to false. The original comparison uses the third and second coordinates of the first pivot. The comparison after reflection and reversal therefore uses the third and first coordinates of the last pivot.

The scope is the integer equal-outer-leg catalogue of reflected reverses. The source question and the book calculation are at https://github.com/the-omega-institute/trureturing/issues/39532 and https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7400389230.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.claim`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantLaunchLabelCollision.result`
- Dependency: [D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame](OctantEdgeSumFrame.md)
