# Rational orthogonal symmetries of the Klein64 output plane

## Abstract

Purity classifies Klein64 outputs up to rational orthogonal similarity.

The output plane is the set of eight-by-eight rational matrices output(x,z), which tensor the two-by-two sheet matrix with diagonal (1+z)/2, (1-z)/2 and off-diagonal x/2 with I/4 on four payload coordinates. A state matrix Q is rational orthogonal when its transpose times Q is the identity; conjugation by Q sends M to QMQ transposed.

**Theorem 1.1 (Equal purity is rational orthogonal similarity).**

Lean statement: `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneSymmetry.purity_eq_iff_orthogonallySimilar`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneSymmetry.purity_eq_iff_orthogonallySimilar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all rational X, Z, Y, W, the traces of the squares of output(X,Z) and output(Y,W) agree exactly when a rational orthogonal eight-by-eight matrix conjugates the first output to the second. The trace of the square is (1+X^2+Z^2)/8, so equal purity is equal squared radius. Conversely, the quarter turn of one sheet tensored with a rational quaternion of norm one rotates the plane by every rational angle, and a sheet reflection supplies the remaining coset; together they carry one point of a rational circle to any other.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/OutputPlane/Klein64OutputPlaneSymmetry.purity_eq_iff_orthogonallySimilar`
- Dependency: [D5/S3/Quantum/AURICOmega/Klein64TwoSheetPurity](../Klein64TwoSheetPurity.md)
