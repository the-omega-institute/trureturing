# Reconstructing the c=48 primary bracket

## Abstract

Reconstructing the c=48 primary bracket

**Theorem 1.1 (The primary product is determined up to sign).**

Lean statement: `D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.bracket_eq_or_eq_neg_of_jacobiOperator_eq`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.bracket_eq_or_eq_neg_of_jacobiOperator_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On the same finite-dimensional weight-three primary space P with a nondegenerate symmetric complex bilinear form, let two alternating brackets have the Ward contractions and cyclic pairings in the Lean statement. Assume dim P is at least three and the first bracket action satisfies the mixed commutator identity. If the two Jacobi operators agree, then the two brackets differ by at most an overall sign. The normalized Jacobi four-form operator is the negative of the Jacobi operator used in the statement.

For the normalized four-form operator F, the Ward contractions recover the bracket Gram operator as (8/88941)(F + (325/8)Id)(F − (3/8)Id). Equal Gram operators give an isometry T relating the two adjoints. The cyclic pairings make T commute with the commutator of the first bracket actions. The mixed operator is invertible on the two adjoint images and the common kernel, so the commutator identity gives commutation with every wedge action. In dimension at least three this forces T to be scalar, and preservation of the bilinear form gives the two possible signs.

## References

- Truth anchor: `D5/S3/VertexAlgebra/StateField/C48MixedPrimarySpectrum.bracket_eq_or_eq_neg_of_jacobiOperator_eq`
- Dependency: [D5/S3/VertexAlgebra/StateField/C48MixedPrimaryOPE](C48MixedPrimaryOPE.md)
