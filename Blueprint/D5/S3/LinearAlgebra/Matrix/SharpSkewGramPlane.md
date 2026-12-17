# Sharp skew realization on a Gram spectral plane

## Abstract

The sharp planar skew interval is determined by the sum of the two Gram column lengths.

**Theorem 1.1 (Orthogonal columns realize exactly the sharp skew interval).**

Lean statement: `D5/S3/LinearAlgebra/Matrix/SharpSkewGramPlane.feasible_iff`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/SharpSkewGramPlane.feasible_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two nonnegative prescribed column lengths, two-dimensional orthogonal columns with the given lengths and an assigned skew entry exist exactly when the absolute skew entry is at most the sum of the lengths.

Necessity bounds the two contributing entries by their column lengths. Sufficiency divides the desired skew entry by the sum of lengths and uses the square root of one minus its square for the other entry of a planar rotation. The zero-sum case uses zero columns.

This supplies the planar algebraic component of a local fluid-rest Hessian compatibility test in the marked radiation constraint.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/SharpSkewGramPlane.feasible_iff`
