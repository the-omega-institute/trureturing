# Ring points of the central-character construction

## Abstract

The central-character construction realizes the finite group over point rings.

Let H be a finite group with central subgroup C identified by a character with the scalar roots of X^(m−1)−1 over a field. Assume m ≥ 2 and a finite listing of distinct roots that factors the polynomial.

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

Every graph permutation of the quotient subdivision lifts to H, the central character supplies the scalar lifts, and the action is faithful. The automorphisms of the transported product are the complete idempotent partitions indexed by H.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsEquiv`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization](CentralCharacterRealization.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints](WeightedPairedConstantPoints.md)
