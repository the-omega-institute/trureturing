# Rational descent of weighted paired graph lifts

## Abstract

Unique root-normalized descent of weighted paired graph lifts.

**Theorem 1.1 (Descent with the root phase fixed).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.normalized_lift_descends`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.normalized_lift_descends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a vertex that reaches all vertices along weak paths and give every edge a nonzero weight. Over a nonzero commutative algebra of a field, any weighted lift has a unique base-field lift with the same permutation and phase one at that vertex. Dividing the phases by their root value gives the base change of this lift. A forward edge multiplies the normalized phase by the ratio of the permuted weight to the original weight. Traversing the edge backwards multiplies by the inverse ratio.

**Theorem 1.2 (Rational lifts on permutation factors).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.normalized_corner`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.normalized_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arity at least two, let the weights be supported exactly on the edges of a finite loopless graph and choose a root from which every vertex is reachable along weak paths. Then each nonzero permutation corner of an actual automorphism has a unique normalized base-field lift and a unique scalar root of unity. The projected automorphism is the base-changed lift multiplied by that scalar. Its value at the image of the root coordinate on the all-ones vector gives the scalar in the corner ring, including when the ring has nilpotents.

**Definition 1.3 (Assembly from a scalar-twisted partition).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.assembleNormalizedPartition`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.assembleNormalizedPartition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For arity at least two, fix a root and a complete orthogonal idempotent partition indexed by row permutations. On every nonzero piece choose a base-field lift with phase one at the root and induced row permutation equal to the index of that piece, together with a root of unity in its corner ring whose order divides the arity minus one. The separate actions assemble to a unique automorphism whose canonical permutation partition is the given one. Under the looplessness, weight-support, and weak reachability hypotheses above, rational descent on each corner gives the converse. This classifies the ring-valued points without a splitting or separability hypothesis on the scalar polynomial.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.assembleNormalizedPartition`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.normalized_corner`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent.normalized_lift_descends`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints](WeightedPairedDigraphRingPoints.md)
