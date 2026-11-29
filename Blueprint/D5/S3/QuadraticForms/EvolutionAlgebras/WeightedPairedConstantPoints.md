# Idempotent partitions for weighted paired automorphisms

## Abstract

Idempotent partitions describe weighted paired automorphisms over rings.

Assume the weighted group action covers every graph permutation. Fix a vertex that can reach every vertex. The scalar polynomial X^(m−1)−1 splits into distinct linear factors over the base field, and the group supplies each listed root by a scalar action over the identity permutation.

**Definition 1.1 (Complete group-indexed partitions).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.Partition`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.Partition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A partition is an orthogonal family of idempotents indexed by the finite group, with sum 1.

**Theorem 1.2 (Recovering the partition).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.exists_partition`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.exists_partition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For each nonzero permutation factor, a fixed lift isolates a scalar root. The distinct roots give a further idempotent decomposition, which is reindexed by the lifted group elements. The zero permutation factors contribute zero.

**Theorem 1.3 (Uniqueness).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.partition_eq`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.partition_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Faithfulness over the base field means distinct group elements differ on some input coordinate. That difference is a unit after transport, forcing the corresponding cross products of idempotents to vanish.

**Definition 1.4 (Constructing an actual automorphism).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply the group actions with the idempotents as coefficients. On each factor the map is one group action, so it is invertible and preserves the actual product.

**Theorem 1.5 (Matrix of the assembled action).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_matrix`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_matrix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The resulting matrix is the sum of the transported group matrices weighted by the partition idempotents.

**Definition 1.6 (All point rings).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.pointsEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.pointsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The correspondence is a bijection over every commutative algebra of points, including zero and nonreduced rings.

**Definition 1.7 (Convolution of partitions).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.convolution`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.convolution` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a group element k, sum p(g)q(h) over all pairs with gh = k.

**Definition 1.8 (Group of idempotent points).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.partitionGroup`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.partitionGroup` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiplication is convolution. The identity is supported at the identity of H, and inversion reindexes by group inverse.

**Theorem 1.9 (Compatibility with composition).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The action of a convolution is the composite of the two assembled actions in the same order.

**Definition 1.10 (Base change of partitions).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.mapPartitionHom`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.mapPartitionHom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Applying a ring homomorphism coefficientwise to a partition defines a group homomorphism.

**Theorem 1.11 (Compatibility with base change).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_map`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_map` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying a ring homomorphism to the action is equivalent to mapping the partition, the group coefficients, and the inputs.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.Partition`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_map`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_matrix`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.assemble_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.convolution`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.exists_partition`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.mapPartitionHom`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.partitionGroup`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.partition_eq`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints.pointsEquiv`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints](WeightedPairedDigraphRingPoints.md)
