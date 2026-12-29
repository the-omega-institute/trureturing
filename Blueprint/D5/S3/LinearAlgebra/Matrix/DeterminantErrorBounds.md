# The change of a determinant under errors in all entries

## Abstract

An error matrix changes an integer determinant by at most the product of the column bounds with errors minus the product without them.

Let m and e be n by n arrays of integers. col(m, j) is the sum of the absolute values of the entries in column j of m, det(m) is the determinant, and prod(f) is the product of f(j) over j < n. columns(m, s) says that col(m, j) is at most s(j) for every j.

Both sides of the bound have the same degree in the entries, so a rational matrix is covered after clearing a common denominator. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (A bound with all mixed terms).**

$${(\forall m, e, s, t, \left(\operatorname{columns}\left(m, s\right) \land \operatorname{columns}\left(e, t\right)\right) \Rightarrow \left(\left|\operatorname{det}\left(m\right)\right| \le \operatorname{prod}\left(s\right) \land \left|\operatorname{det}\left(m + e\right) - \operatorname{det}\left(m\right)\right| \le \operatorname{prod}\left(s + t\right) - \operatorname{prod}\left(s\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/DeterminantErrorBounds.determinant_error_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference of the two products contains all mixed terms of the errors.

This is Omega.Determinant.det_perturbation_of_le.

**Theorem 1.2 (A certificate that a determinant is not zero).**

$${(\forall m, e, s, t, \left(\left(\operatorname{columns}\left(m, s\right) \land \operatorname{columns}\left(e, t\right)\right) \land \operatorname{prod}\left(s + t\right) - \operatorname{prod}\left(s\right) < \left|\operatorname{det}\left(m\right)\right|\right) \Rightarrow \operatorname{det}\left(m + e\right) \ne 0)}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/DeterminantErrorBounds.determinant_nonzero_of_error_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The statement holds for every error array within the bounds.

This is Omega.Determinant.det_ne_zero_of_perturbation.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/DeterminantErrorBounds.determinant_error_bound`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/DeterminantErrorBounds.determinant_nonzero_of_error_bound`
