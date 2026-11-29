# Ring points of the central-character construction

## Abstract

The central-character construction realizes the finite group over point rings.

Let H be a finite group with central subgroup C identified by a character with the scalar roots of X^(m−1)−1 over a field. Assume m ≥ 2.

**Definition 1.1 (The weighted product over the point ring).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointProduct`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Transport the central-character edge weights to the point ring and form the paired multilinear product on the quotient subdivision.

**Definition 1.2 (The prescribed group over every algebra of points).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a distinct linear factorization of the scalar polynomial, the automorphisms of the transported product are in bijection with the complete idempotent partitions indexed by H. Every graph permutation of the quotient subdivision lifts to H, the central character supplies the scalar lifts, and the action is faithful.

**Definition 1.3 (The finite constant group over point rings).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A primitive root of order m−1 gives the distinct scalar roots as its powers of exponents 0 through m−2. These supply the linear factorization of X^(m−1)−1. The automorphisms over each point ring form the group of H-indexed idempotent partitions under convolution.

**Theorem 1.4 (Naturality of the group equivalence).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv_natural`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A ring homomorphism applied to the action on a coordinate yields the action of the mapped partition on the mapped input at that coordinate.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv_natural`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization](CentralCharacterRealization.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints](WeightedPairedConstantPoints.md)
