# Necessary conditions for constant automorphism points

## Abstract

Constant points force split separable scalars and a central cyclic subgroup.

Write n = m − 1 > 0 and choose a finite basis of a nonzero algebra over a field K. The product is m-linear. A nonempty basis supplies a diagonal entry from which to recover a scalar.

**Definition 1.1 (Scalar automorphisms).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.scalarAut`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.scalarAut` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An nth root of unity acts by multiplication. Multilinearity scales the product by the mth power, which equals the scalar itself.

**Theorem 1.2 (The central scalar subgroup).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.scalarAut_closedCentral`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.scalarAut_closedCentral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Linear maps commute with scalar multiplication. The image is defined on every point ring by vanishing off-diagonal entries, equality of the diagonal entries, and the nth-power relation on one diagonal entry.

**Definition 1.3 (Coefficient extension).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.extendProduct`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.extendProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Extend the structure constants of the product in the coordinate basis to the given commutative algebra of points.

**Definition 1.4 (The constant point hypothesis).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.HasConstantPoints`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.HasConstantPoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Fix an action of the finite group over K. Over every commutative K-algebra in the universe of K, an equivalence describes the automorphisms of the extended product by complete orthogonal idempotent partitions. Each matrix entry is the partition-weighted sum of the corresponding extended action coefficients.

**Theorem 1.5 (Splitting and the central cyclic subgroup).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.constant_points_necessary`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.constant_points_necessary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the point description to the universal scalar over K[X]/(X^n−1). One diagonal entry puts the generator in the image of the algebra map from K-valued functions on the group, so that map is surjective. The product of the linear factors for the distinct values of a preimage annihilates the generator, forcing X^n−1 to split and be separable. Its n distinct roots give a primitive root. Over K every complete orthogonal partition selects a single group element. Faithfulness then identifies the scalar roots of unity with a central cyclic subgroup of order n.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.HasConstantPoints`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.constant_points_necessary`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.extendProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.scalarAut`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/ConstantSchemeNecessity.scalarAut_closedCentral`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor](PairedDigraphAutomorphismFunctor.md)
