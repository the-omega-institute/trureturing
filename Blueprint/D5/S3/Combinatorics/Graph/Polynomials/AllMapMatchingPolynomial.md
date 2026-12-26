# Finite label averages

## Abstract

For a positive label count the all-map determinant average is monic, has degree equal to the vertex count, and has only real zeros.

**Theorem 1.1 (Degree and normalization).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.allMapPoly_monic_natDegree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.allMapPoly_monic_natDegree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Normalize the sum of monic characteristic polynomials by the number of all vertex-to-label maps. Each characteristic polynomial has degree equal to the vertex count, so the average has leading coefficient one at that degree.

**Theorem 1.2 (Real zeros of the finite label average).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.allMapPoly_real_rooted`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.allMapPoly_real_rooted` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the product of vertices and labels, form the Hermitian matrix of imaginary edge signs. A principal minor retaining one index per vertex is the determinant for the corresponding labelling, with ties contributing zero off the diagonal. Extraction of the coefficient whose block exponents are each one less than the label count gives the sum over all maps. Upper-half-plane nonvanishing follows from the grouped determinant lemma. Conjugation invariance excludes lower-half-plane zeros.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.allMapPoly_monic_natDegree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/AllMapMatchingPolynomial.allMapPoly_real_rooted`
- Dependency: [D5/S3/Combinatorics/Graph/Polynomials/GroupedDeterminant](GroupedDeterminant.md)
