# Projective intersection profiles

## Abstract

Invertible coordinate changes preserve the projective intersection profile.

For a subspace U over the base field, the pairs (x,y) in U × U satisfying r y = s x form a subspace. Its dimension describes the multiplier domain for the slope with homogeneous coordinates (r,s).

**Theorem 1.1 (Projective invariance).**

Lean statement: `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.finrank_slopePairs_mix`

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.finrank_slopePairs_mix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An invertible matrix over the base field acts on the pair and on the slope coordinates by the same linear transformation. The determinant of the two transformed columns equals the original determinant multiplied by the matrix determinant. The two spaces of constrained pairs are linearly equivalent.

In a cyclic orbit code, a nonzero finite slope gives a scalar intersection. For a multiplier outside the base field, every point of its fractional-linear orbit is again a nonzero finite slope. A search for the largest scalar intersection can therefore use one representative per such orbit. The homogeneous profile also has a vertical chart for the pole.

**Definition 1.2 (Finite slope).**

Lean statement: `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.slopePairs_equiv_domain`

*Formalization.* `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.slopePairs_equiv_domain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When r is nonzero, projection to the first coordinate recovers the elements of U whose images under multiplication by s/r also lie in U.

**Definition 1.3 (Vertical slope).**

Lean statement: `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.slopePairs_equiv_vertical`

*Formalization.* `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.slopePairs_equiv_vertical` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When r is zero and s is nonzero, the first coordinate is zero, and projection to the second coordinate gives a linear equivalence with U.

## References

- Truth anchor: `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.finrank_slopePairs_mix`
- Truth anchor: `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.slopePairs_equiv_domain`
- Truth anchor: `D5/S3/LinearAlgebra/ProjectiveIntersectionProfile.slopePairs_equiv_vertical`
