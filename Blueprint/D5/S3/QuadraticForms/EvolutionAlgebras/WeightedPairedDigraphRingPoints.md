# Weighted paired digraphs over commutative rings

## Abstract

Weighted paired graph automorphisms on permutation corners of commutative rings.

The constant products on the two tagged vertex copies form a basis over any commutative ring. The weighted adjacency enters through the invertible block map (a,b) ↦ ((I + W)a + b,a).

**Definition 1.1 (Weights on and off the graph).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.UnitWeights`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.UnitWeights` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each edge weight is a unit and each off-edge weight is zero.

**Definition 1.2 (Matrix of the actual action).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.automorphismMatrix`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.automorphismMatrix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The matrix is taken in the natural basis on the two vertex copies.

**Theorem 1.3 (Change of coefficients).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.product_map`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.product_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Entrywise application of a ring homomorphism to the product agrees with evaluating the transported product on transported inputs.

**Theorem 1.4 (Canonical permutation factors).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.monomial`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arity at least two, preservation of mixed and constant basis products gives a complete orthogonal idempotent family indexed by the row permutations.

**Theorem 1.5 (Paired action on a nonzero factor).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.classify_corner`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.classify_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

With a loopless graph and unit edge weights, the forward permutation σ preserves the graph and acts on both vertex copies. Both basis vectors at v have the same phase λ(v), a root of λ(v)^(m−1) = 1 in the corner ring. Projected weights satisfy w(v,u)λ(u) = λ(v)w(σ(v),σ(u)).

**Theorem 1.6 (Scalar relative to a fixed lift).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.recover_corner`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.recover_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If one vertex reaches all the others, fixing a group element with the same graph permutation leaves a unique scalar root relating its projected action to the given automorphism.

**Theorem 1.7 (Idempotents from a split polynomial).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.split_root_partition`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.split_root_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A polynomial split into distinct linear factors over the base field yields a complete idempotent partition of any ring-valued root. On each factor the root agrees with the corresponding base-field root.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.UnitWeights`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.automorphismMatrix`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.classify_corner`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.monomial`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.product_map`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.recover_corner`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints.split_root_partition`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra](WeightedPairedDigraphEvolutionAlgebra.md)
