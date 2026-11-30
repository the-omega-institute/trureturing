# Positive semidefiniteness of the pentagon circulant

## Abstract

The five-cycle circulant has an exact division-free positivity criterion.

**Definition 1.1 (Five-cycle matrix with a common edge weight).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant`

*Formalization.* `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix on Fin 5 is the circulant with first row (1, t, 0, 0, t). The definition of its entries needs only zero and one.

**Theorem 1.2 (Exact positive semidefiniteness criterion).**

Lean statement: `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant_posSemidef_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant_posSemidef_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a linearly ordered commutative ring with strict ordered-ring laws and trivial star, the matrix is positive semidefinite exactly when 0 ≤ 1 + 2t and t² + t ≤ 1. The first condition is automatic for t ≥ 0.

The constant vector gives the first inequality. The vector (−1, 1, −t, 0, t) gives the second. For sufficiency, subtract the coordinate sum from five times each coordinate to obtain a vector of sum zero. Multiplying the quadratic form by 25(2 − t) gives a sum of squares in those centered coordinates, a nonnegative remainder with factor 1 − t − t², and a nonnegative constant-mode term. The two inequalities ensure 2 − t > 0.

## References

- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant`
- Truth anchor: `D5/S3/FiniteGroups/GroupAlgebra/PentagonCirculant.pentagonCirculant_posSemidef_iff`
