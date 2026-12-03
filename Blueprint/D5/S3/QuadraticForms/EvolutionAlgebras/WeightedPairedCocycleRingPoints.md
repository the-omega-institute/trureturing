# Cocycle lifts over commutative coefficient rings

## Abstract

Idempotent corners preserve the cocycle lifts over commutative algebras.

For the weighted paired algebra of a normalized cocycle, use the complete orthogonal decomposition indexed by row-to-column permutations of the two tagged vertex copies. On every nonzero component, normalized descent gives a field lift and an arbitrary scalar root in the corner ring.

**Definition 1.1 (The row permutation of a quotient element).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.row`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.row` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inverse of the paired left translation gives the row-to-column permutation.

**Theorem 1.2 (The unique quotient label and corner root).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.corner_lift`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.corner_lift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The graph permutation is one left translation. The normalized phases of that translation are identified by their value at core 1 and propagation along the connected support. The scalar multiplier lies in the roots of unity of the corner ring.

**Definition 1.3 (Data over a coefficient algebra).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.CornerPoints`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.CornerPoints` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A complete idempotent partition is accompanied by its quotient label and a scalar root on each nonzero corner. Zero corners carry no choices.

**Definition 1.4 (Joint reconstruction).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.assemble`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.assemble` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

On each nonzero corner assemble the normalized lift with its specified scalar. The complete partition reconstructs an actual product-preserving invertible map.

**Definition 1.5 (All automorphisms over each coefficient ring).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.cornerPointsEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.cornerPointsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Assembly is surjective by normalized descent. For injectivity recover the partition by the permutation idempotents, the label by the row permutation, and the scalar by the action at the translated identity core. The result includes the zero ring and nonreduced coefficient rings.

**Definition 1.6 (Quotient partition and scalar coordinates).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the partition to row permutations of quotient elements. The product of the corner rings is the coefficient ring, so the independent corner roots assemble to a single scalar root.

**Theorem 1.7 (The weighted sum formula).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_apply`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiply the idempotent-weighted sum of the normalized actions by the scalar.

**Theorem 1.8 (Base change on all coefficient rings).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_natural`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transporting the idempotents and the scalar commutes with applying the assembled action to transported coordinates.

**Definition 1.9 (Twisted convolution).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.twistedMul`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.twistedMul` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The quotient partition is convolved in the order of the quotient group. The new scalar is the product of the two scalars times the sum of c(q,r) weighted by the common idempotents of q and r.

Projecting to the partition gives the quotient map to the finite constant group Q. Its kernel consists of pairs (δ_1,u), with u in μ_(m−1) of the coefficient ring. The identities c(1,q)=c(q,1)=1 make this kernel central. Over K the rational section is q ↦ (δ_q,1), where δ_q is the partition supported at q. Its multiplication defect is c(q,r).

**Theorem 1.10 (The group operation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composition of automorphisms corresponds to the twisted convolution of point data.

**Definition 1.11 (The full group at each coefficient algebra).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsMulEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bijection from point data respects multiplication, including on algebras with nilpotent coefficients and on the zero algebra.

**Theorem 1.12 (Transport of the actual automorphisms).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.baseChange_apply`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.baseChange_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The base-change map acts by applying the coefficient map to all coordinates.

**Definition 1.13 (Natural isomorphism of group-valued functors).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsIso`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsIso` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The group equivalences assemble over the category of commutative K-algebras. On each algebra homomorphism the scalar and the idempotents are mapped coefficientwise.

**Definition 1.14 (Representing the underlying functor).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.coordinatePointsIso`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.coordinatePointsIso` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The coordinate algebra is the tensor product of the quotient by X^(m−1)−1 and the function algebra on Q. The group structure on its points is the twisted convolution. By Yoneda, the natural group-valued isomorphism together with this representation identifies the affine automorphism group scheme with the cocycle extension.

Write n for m−1. In an abstract central extension of the constant group Q by μ_n, a normalized rational section s gives the cocycle c(q,r)=s(q)s(r)s(qr)⁻¹ in the central kernel μ_n(K). Translating by s(q) identifies each fibre with μ_n and gives the twisted law above. The Lean isomorphisms start with c and construct the represented automorphism functor.

The scalar kernel μ_n may be nonsplit or nonreduced. If a quotient fibre is given by z^n=b for b outside (K×)^n, it has no K-point and the projection has no rational section.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.CornerPoints`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.assemble`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.baseChange_apply`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.coordinatePointsIso`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.cornerPointsEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.corner_lift`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsIso`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.pointsMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_apply`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.points_natural`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.row`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRingPoints.twistedMul`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphAutomorphismFunctor](PairedDigraphAutomorphismFunctor.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization](WeightedPairedCocycleRealization.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedConstantPoints](WeightedPairedConstantPoints.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent](WeightedPairedRationalDescent.md)
