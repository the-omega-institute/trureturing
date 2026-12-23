# Affine masking and three-sample detection

## Abstract

An affine analytic background can mask a mirror pole pair at two locations, while three distinct heights admit a background-independent negative vector.

Take the scalar residue one in the matrix mirror transfer with poles i and minus i. The scalar transfer is R(z) = 1/(i-z) + 1/(-i-z) + beta z, where beta is any real number. Its Nevanlinna Gram at imaginary heights a and b above one has entry beta + 2(ab-1)/((a squared minus one)(b squared minus one)). The affine term contributes the constant kernel beta. The pole locations and residues are unchanged. This is a finite rational model, with no assumption of RH and no identification with a completed-zeta, Petersson, or theta-lift transfer.

**Theorem 1.1 (The exact masking threshold at heights two and three).**

Lean statement: `D5/S3/Weil/Pick/AffineMirrorSampling.two_sample_posSemidef_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Pick/AffineMirrorSampling.two_sample_posSemidef_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real beta, the complete two-location Gram at 2i and 3i is positive semidefinite if and only if beta is at least one twelfth. The necessity follows by evaluating the quadratic form at the vector (2,-3), which gives beta minus one twelfth. For sufficiency, write the Gram as one twelfth times the outer product of (3,2) with itself, plus beta minus one twelfth times the outer product of (1,1) with itself. Both coefficients are nonnegative precisely on the stated side of the threshold. The equality case is included and gives a singular positive Gram. Thus a nonzero mirror residue can pass a prescribed two-location test after an analytic affine correction.

**Theorem 1.2 (Three distinct heights detect every real affine slope).**

Lean statement: `D5/S3/Weil/Pick/AffineMirrorSampling.three_sample_not_posSemidef`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Pick/AffineMirrorSampling.three_sample_not_posSemidef` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real beta and every three pairwise distinct real heights a,b,c greater than one, the full Gram at ia,ib,ic is not positive semidefinite. No ordering of the heights is required. Use the real vector (a(b-c), b(c-a), c(a-b)). Its coordinate sum vanishes, so the entire constant background cancels for every beta. The remaining quadratic value is minus twice the square of (a-b)(b-c)(c-a), divided by (a squared minus one)(b squared minus one)(c squared minus one). Pairwise distinctness makes the numerator strictly negative and heights above one make the denominator strictly positive. This gives a negative vector even at beta zero, where the three-by-three determinant vanishes. The detection result depends on the rank-one constant background. A general positive kernel can act on the cancelling vector and requires its own bound or realization identity. Positive definite unitary theta-lift Gram data alone supplies neither that identity nor a scalar Hermite–Biehler or Krein realization.

## References

- Truth anchor: `D5/S3/Weil/Pick/AffineMirrorSampling.three_sample_not_posSemidef`
- Truth anchor: `D5/S3/Weil/Pick/AffineMirrorSampling.two_sample_posSemidef_iff`
- Dependency: [D5/S3/Weil/Pick/TwoPointMirrorPortCriterion](TwoPointMirrorPortCriterion.md)
