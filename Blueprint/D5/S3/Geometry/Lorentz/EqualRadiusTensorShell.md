# Equal-radius tensor emission shell

## Abstract

A noncommuting two-species matter pencil has an exact mixed tensor emission shell at a common momentum radius.

**Theorem 1.1 (A shell with a nonzero transverse mixed gradient).**

Lean statement: `D5/S3/Geometry/Lorentz/EqualRadiusTensorShell.equal_radius_tensor_shell`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/EqualRadiusTensorShell.equal_radius_tensor_shell` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let the real two-dimensional mass-squared and spatial gradient matrices M and C be positive definite and noncommuting. The gradient matrix is bounded above by the identity. Fix a positive radius r such that the mass-squared matrix is bounded above by r squared times the identity. The squared-energy matrix A is M plus r squared times C.

There are distinct columns of an orthogonal eigenbasis for A with positive energies eH greater than eL, given by the positive square roots of the eigenvalues. There are positive x and z with x squared plus z squared equal to r squared. The matter momenta (x, 0, z) and (x, 0, minus z) differ by (0, 0, eH minus eL). The product of x squared and the mixed entry of the gradient matrix in the chosen basis is nonzero.

The commutator with C survives addition of the gradient term to M. In the spectral basis a repeated eigenvalue or a zero mixed gradient entry would make that commutator vanish. The upper matrix bound controls the energy gap, allowing a strictly positive transverse component.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/EqualRadiusTensorShell.equal_radius_tensor_shell`
