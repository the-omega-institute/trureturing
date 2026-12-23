# Strict radial comparison for a two-species rest cut

## Abstract

For a two-species scalar multiplet with positive mass and gradient matrices and a nonzero commutator, the normalized rest moment is positive and strictly decreases with radius.

**Theorem 1.1 (The normalized moment decreases strictly).**

Lean statement: `D5/S3/Geometry/Lorentz/RestCutMoment.strictly_decreasing_moment`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/RestCutMoment.strictly_decreasing_moment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Use a real symmetric two-by-two mass-squared matrix with positive leading diagonal entry and positive determinant. In a basis with diagonal spatial gradient matrix, require both gradient entries positive and the mass–gradient commutator nonzero.

The radial determinant is the determinant of the mass-squared matrix plus squared radius times the gradient matrix. For two ordered nonnegative squared radii, the normalized moment at the larger radius is strictly between zero and the normalized moment at the smaller radius. The normalized moment is twice the square of the independent commutator entry divided by the positive square root of the radial determinant.

The mass assumptions force the second diagonal entry positive. Both diagonal factors in the radial determinant then increase strictly and stay positive. Comparing their products gives a strict determinant gap, which reverses the order after taking the reciprocal square root.

The normalized moment corresponds to the scalar coefficient of the joint rest spectral measure after removing its common geometric factor. The measure itself and the phase-space normalization come from the separate field-theory calculation.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/RestCutMoment.strictly_decreasing_moment`
