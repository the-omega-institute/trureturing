# Realizing normalized cocycles by terminal subdivision weights

## Abstract

Terminal subdivision weights realize a normalized scalar cocycle.

Fix a field K, an arity m at least two, and a finite group Q. Write n for m−1. Q may be nonabelian. The graph is the subdivided right Cayley digraph with different path lengths for different labels, including the extra identity label. Every support automorphism is a left translation.

This construction addresses the normalized weighted realization direction of the rational-lift criterion in trureturing issue 35787, https://github.com/the-omega-institute/trureturing/issues/35787#issuecomment-7257901856. The broader questions on higher-arity evolution algebras appear in Question 43 of the survey https://arxiv.org/html/2610.22248v1#Thmquestion43. Elduque and Labra give the binary graph group-scheme sequence in Theorem 3.2 of https://arxiv.org/html/1902.02191#S3.Thmtheorem2.

**Definition 1.1 (Normalized scalar cocycles).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.Cocycle`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.Cocycle` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The values are n-th roots of unity. Both identity arguments give one. The law is c(q,r)c(qr,x) = c(r,x)c(q,rx).

**Definition 1.2 (The twisted group over a coefficient ring).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.Extension`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.Extension` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given a coefficient map φ from K to S, the underlying pairs are (u,q) with u an n-th root in S and q in Q. The product of (u,q) and (v,r) is (uvφ(c(q,r)),qr). This formula uses the group product of Q in the displayed order.

The quotient projection sends (u,q) to q. Its kernel consists of the scalar pairs (u,1), which are central by normalization of c. Over K the normalized rational section sends q to (1,q) in these pair coordinates, or to (δ_q,1) in partition and scalar coordinates, where δ_q is one at q and zero elsewhere.

In an abstract central extension of the constant group Q by μ_n, a normalized rational section s chooses a K-point in each quotient fibre with s(1)=1. The element s(q)s(r)s(qr)⁻¹ belongs to μ_n(K) and defines c(q,r). Associativity and centrality give the cocycle law. The Lean construction takes that normalized cocycle as input.

**Definition 1.3 (Support and terminal weights).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.weight`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.weight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use zero off support and one on every arrow except the final arrow of the path from x to xt. That arrow has weight c(x,t), with t the group value of the label.

**Theorem 1.4 (Unit weights on support).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.unitWeights`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.unitWeights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each supported weight is the value of a root of unity, so its image under any coefficient map is a unit. Off support the coefficient is zero.

**Definition 1.5 (The normalized left-translation lift).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.normalizedParameters`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.normalizedParameters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Left translation by q has phase c(q,x) at core x and at each internal vertex on a path starting at x. An ordinary arrow has equal phases at its endpoints. The final arrow uses c(x,t)c(q,xt) = c(q,x)c(qx,t).

**Theorem 1.6 (Normalization at the identity core).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.normalizedParameters_root`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.normalizedParameters_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The phase at core 1 is c(q,1), which is one.

**Definition 1.7 (Lifts over arbitrary coefficient rings).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointParameters`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointParameters` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At every vertex of origin x the phase of (u,q) is uφ(c(q,x)). The scalar u can be any n-th root in S. This definition also applies to nonreduced rings and the zero ring.

**Theorem 1.8 (Recovering the scalar).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointParameters_root`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointParameters_root` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation at core 1 returns u.

**Definition 1.9 (Composition of weighted lifts).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.groupAction`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.groupAction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Applying the lift of r and then the lift of q gives scalar multiplier φ(c(q,r)) relative to the normalized lift of qr. Including the independent scalars gives the full twisted multiplication of pairs.

**Theorem 1.10 (Transport of the lifted action).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointAction_natural`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointAction_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Applying a ring homomorphism to the output of the lift agrees with the transported lift on the transported coordinate vector.

**Definition 1.11 (Exhaustion of field automorphisms).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.fieldMulEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.fieldMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Classify the weighted paired automorphisms by their graph permutation and phase. The graph permutation specifies q, and connectivity and the unit weights make the ratio to the normalized lift constant. Its value at core 1 determines u.

**Definition 1.12 (Realization for every finite quotient).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.finiteFieldRealization`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.finiteFieldRealization` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose distinct natural numbers for the labels to construct the graph. The twisted group is isomorphic to the full automorphism group of the resulting algebra over K.

For general commutative K-algebras, a point of the constant quotient is an idempotent partition indexed by Q. On each nonzero corner the lift belonging to that quotient element can be multiplied by an arbitrary scalar root of the corner. The companion ring-points construction assembles these actions, proves the natural group-valued isomorphism, and identifies the representing algebra. Yoneda then identifies the corresponding affine group scheme.

The scalar kernel μ_n can be nonsplit or nonreduced. A quotient fibre of Kummer form z^n=b with b outside (K×)^n has no K-point, so an extension with such a fibre admits no rational section of the required kind.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.Cocycle`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.Extension`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.fieldMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.finiteFieldRealization`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.groupAction`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.normalizedParameters`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.normalizedParameters_root`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointAction_natural`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointParameters`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.pointParameters_root`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.unitWeights`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedCocycleRealization.weight`
- Dependency: [D5/S3/FiniteGroups/CayleyDigraph/Subdivision](../../FiniteGroups/CayleyDigraph/Subdivision.md)
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphRingPoints](WeightedPairedDigraphRingPoints.md)
