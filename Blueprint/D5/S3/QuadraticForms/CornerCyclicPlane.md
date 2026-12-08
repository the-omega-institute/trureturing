# A symplectic plane for a rotation of order three

## Abstract

Quadratic refinements of binary alternating forms.

Let V be a vector space over the two-element field, and let B be an alternating bilinear form. Let T be an invertible linear map preserving B. Assume that its cube is the identity and that zero is its only fixed vector. Write q(x) for the pairing of x with its image under T.

**Theorem 1.1 (The rotation recovers the polar form).**

$$\operatorname{q}\left(x + y\right) = \operatorname{q}\left(x\right) + \operatorname{q}\left(y\right) + \operatorname{B}\left(x, y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/CornerCyclicPlane.refinement_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The sum of a vector, its image and its second image is fixed by T, so this sum vanishes. Expanding q on a sum of two vectors and using this relation in the two cross terms yields their pairing.

**Theorem 1.2 (A stable nondegenerate plane and its orthogonal complement).**

$$\operatorname{StableOrthogonalPlaneSplitting}\left(V, B, T\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/CornerCyclicPlane.split_plane` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume also that V is finite-dimensional and nonzero and that B is nondegenerate. Some x has q(x) equal to one. The vectors x and T(x) span a two-dimensional subspace W. Both W and its orthogonal complement are stable under T and have nondegenerate restricted forms. Their direct sum is V.

If q vanished everywhere, polarization would force B to vanish. For x of value one, the two spanning vectors pair to one and each pairs to zero with itself. This proves their independence and nondegeneracy on W. The orbit relation preserves W, and the isometry preserves its orthogonal complement.

## References

- Truth anchor: `D5/S3/QuadraticForms/CornerCyclicPlane.refinement_add`
- Truth anchor: `D5/S3/QuadraticForms/CornerCyclicPlane.split_plane`
