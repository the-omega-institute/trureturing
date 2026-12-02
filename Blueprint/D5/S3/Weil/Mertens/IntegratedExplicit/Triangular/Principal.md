# The principal arithmetic term

## Abstract

The triangular principal Mangoldt sum

**Definition 1.1 (The strict triangular Mangoldt sum).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal.smoothedMangoldt`

*Formalization.* `D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal.smoothedMangoldt` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The natural range ends at ceil(x)-1, exactly the natural numbers n<x. Lambda is the actual von Mangoldt function and Lambda(0)=Lambda(1)=0. At integer endpoints the entering term has weight zero. For x<=0 the range is empty.

**Theorem 1.2 (The full principal Mangoldt sum).**

Lean statement: `D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal.principal_smoothedCharacterSum_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal.principal_smoothedCharacterSum_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a prime modulus p, the real principal character sum equals smoothedMangoldt(p). Every nonzero n<p is a unit modulo p and the principal character is one there; Lambda(0)=0 removes the zero term. This identity needs no zero hypothesis and retains prime powers. PrincipalTriangleLower uses it for its unconditional Chebyshev lower bound.

## References

- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal.principal_smoothedCharacterSum_eq`
- Truth anchor: `D5/S3/Weil/Mertens/IntegratedExplicit/Triangular/Principal.smoothedMangoldt`
- Dependency: [D5/S3/Arith/PrimitiveRoot/CharacterSieve](../../../../Arith/PrimitiveRoot/CharacterSieve.md)
