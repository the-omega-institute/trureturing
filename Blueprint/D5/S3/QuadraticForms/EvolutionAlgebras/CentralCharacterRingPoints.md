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

**Theorem 1.5 (Exact criterion for finite constant automorphism points).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.constant_points_iff`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.constant_points_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a field K, a finite group H and n > 0. A product of arity n+1 on a nonempty finite coordinate space exists with a faithful action of H and a coefficientwise bijection from complete partitions to all automorphisms over every commutative K-algebra of the base field's universe exactly when K has a primitive nth root and H contains a central cyclic subgroup C of order n.

For sufficiency, the primitive root counts the scalar roots of unity and gives a character by the isomorphism of cyclic groups of equal cardinality. Use the weighted paired product on the quotient subdivision, with twice the vertex set as the coordinate index. Mapping the structure constants agrees with the transported weighted product on each basis tuple and therefore on every tuple. The equivalences respect convolution. Coordinatewise naturality on a singleton partition and a basis vector gives the base change of each fixed group action coefficient. The assembled matrix sums those coefficients with the idempotent weights of the full partition.

The quotient subdivision is finite, nonempty, loopless and strongly connected. Its edge weights are nonzero exactly on the arrows, and they remain so under every extension field embedding. With arity n+1 at least two, CentralCharacterRealization.simple_over proves simplicity of this same coordinate product over each extension field. Its product span is nonzero and every submodule that absorbs products with an input in it is zero or the whole space.

For necessity, constant_points_necessary applies to every nonempty finite coordinate space with the stated fixed faithful action and all-ring coefficient formula. The universal scalar root forces the scalar polynomial to split with distinct roots, and the scalar automorphisms over K lift to the central cyclic subgroup of H.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.constant_points_iff`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRingPoints.pointsMulEquiv_natural`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/CentralCharacterRealization](CentralCharacterRealization.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity](ConstantSchemeNecessity.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints](WeightedPairedConstantPoints.md)
