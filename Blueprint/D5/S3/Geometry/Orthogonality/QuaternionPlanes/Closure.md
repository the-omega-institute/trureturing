# Ternary Closure of Quaternion Planes

## Abstract

The Hamilton coefficient pairing and ternary closure of subspaces of dimension at most two.

**Definition 1.1 (Hamilton coefficient pairing).**

Lean statement: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.pairing`

*Formalization.* `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.pairing` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over a commutative ring, pair two Hamilton quaternions by taking the real part of the conjugate of the first times the second.

**Theorem 1.2 (Orthogonal dimension).**

Lean statement: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.finrank_orthogonal`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.finrank_orthogonal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over any field, the orthogonal complement of a Hamilton quaternion subspace has dimension four minus the dimension of the subspace.

The four coordinate quaternions detect the four coefficients, so the form is nondegenerate over every field. Apply the finite-dimensional orthogonal-complement formula.

**Theorem 1.3 (Ternary closure).**

Lean statement: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.triple_mem_of_finrank_le_two`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.triple_mem_of_finrank_le_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every subspace of dimension at most two over a field, the product of three members with conjugation in the middle remains a member.

Expand in two generators. Whenever adjacent slots repeat a generator, its norm square acts as a scalar. For a repeated outer slot, the real-part identity reduces the term to a linear combination of the two generators.

In particular the common orthogonal complement of two independent quaternions is closed. In the rational case, multiplying the ternary product on the left by the conjugate of either orthogonal quaternion gives real part zero. Its norm square is the product of the four norm squares and is the sum of the squares of its three imaginary coordinates.

## References

- Truth anchor: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.finrank_orthogonal`
- Truth anchor: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.pairing`
- Truth anchor: `D5/S3/Geometry/Orthogonality/QuaternionPlanes/Closure.triple_mem_of_finrank_le_two`
