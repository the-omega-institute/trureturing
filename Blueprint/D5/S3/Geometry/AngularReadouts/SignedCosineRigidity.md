# Common squared cosine on signed sums

## Abstract

A common squared cosine on signed sums has a quadratic test and an exact classification for dependent nonzero families.

**Theorem 1.1 (The test with at most two negative signs).**

Lean statement: `D5/S3/Geometry/AngularReadouts/SignedCosineRigidity.signed_cosine_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/SignedCosineRigidity.signed_cosine_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a nonzero reference and a real candidate squared cosine. For a finite vector family, having that squared cosine at every nonzero signed sum is equivalent to testing the all-positive choice and the choices with one or two negative signs. A zero signed sum imposes no squared-cosine test.

The same condition is equivalent to vanishing of every off-diagonal entry of the cosine-deviation bilinear form on the family and vanishing of the sum of its diagonal entries. This form subtracts the candidate times the squared reference norm times the inner product from the product of the two reference inner products. A zero signed sum makes the associated quadratic form vanish automatically. The two-sign mixed difference isolates each off-diagonal entry, after which the all-positive test gives the diagonal sum.

**Theorem 1.2 (Classification for dependent nonzero families).**

Lean statement: `D5/S3/Geometry/AngularReadouts/SignedCosineRigidity.dependent_common_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/SignedCosineRigidity.dependent_common_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a linearly dependent finite family of nonzero vectors, a common squared cosine exists exactly when all the vectors lie on one line through the origin or every vector is orthogonal to the nonzero reference.

A nonzero coefficient in a dependence gives a family vector that is null for the cosine-deviation form. For a nonzero common cosine square, removing an appropriate multiple of this null vector makes each residual orthogonal to the reference. All diagonal entries then have the same nonpositive sign. Their sum can vanish only when every residual is zero. For a zero cosine square, the diagonal sum is a sum of squares of reference inner products, which gives orthogonality. Conversely, collinearity and orthogonality each supply a common cosine square.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/SignedCosineRigidity.dependent_common_iff`
- Truth anchor: `D5/S3/Geometry/AngularReadouts/SignedCosineRigidity.signed_cosine_iff`
