# Self-injectivity for recursive degree-initial decompositions

## Abstract

Self-injectivity at minimal primes for the modified degree-initial recursion.

**Theorem 1.1 (Self-injectivity of the recursive quotient at minimal primes).**

Lean statement: `D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/Recursion.injective_atMinimalPrimes`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/Recursion.injective_atMinimalPrimes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be an ideal in a polynomial ring over a field in finitely many variables. If I satisfies the modified degree-initial recursion, then its quotient localized at any minimal prime is self-injective. The induction treats zero, unit, and variable-power ideals, and uses both child ideals at a split. At a split, unmixedness of the original ideal supplies the common component dimension needed to transfer self-injectivity from the initial quotient.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/Recursion.injective_atMinimalPrimes`
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/AffinePrimeDimension](AffinePrimeDimension.md)
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/DegreeReesTransfer](DegreeReesTransfer.md)
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/InitialBranches](InitialBranches.md)
