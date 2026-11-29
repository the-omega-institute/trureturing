# The central extension of normalized weighted paired automorphisms

## Abstract

The normalized section and scalar cocycle of weighted paired automorphisms.

Question 43 in the survey by Kaygorodov, Martín González and Viruel asks which automorphism group scheme results extend to higher arity. Consider a finite loopless directed graph over a field K, with a root v₀ joined to every vertex by a weak path. Each edge weight is a unit in K, and w(v,u) is zero off the graph. After any unital coefficient map φ from K into a commutative ring S, the edge weights remain units and the off-graph weights remain zero. The mixed basis products vanish. The two constant basis products at v are eᵥ + fᵥ + ∑ᵤ w(v,u)eᵤ and eᵥ. Write n = m − 1 for arity m ≥ 2. The binary background is Elduque and Labra, Evolution algebras, automorphisms, and graphs, Theorem 3.2 and Example 3.5, arXiv:1902.02191.

**Definition 1.1 (Composition of weighted lifts).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.parametersGroup`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.parametersGroup` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A lift acts on both tags by the same support permutation and the same vertex phase. Composition of the q-lift after the r-lift takes the q-phase at r(v) times the r-phase at v.

**Definition 1.2 (The liftable graph permutations).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftable`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftable` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Q₀ is the image of the group of admissible field parameters in the support automorphism group.

**Definition 1.3 (Projection to the liftable group).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftableQuotient`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftableQuotient` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Keep the permutation and regard it as an element of Q₀.

**Definition 1.4 (Scalar embedding).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.scalar`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.scalar` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A root of unity gives the identity permutation with that same phase at every vertex.

**Definition 1.5 (The normalized rational lift).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.normalizedSection`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.normalizedSection` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

On every quotient fibre choose its unique parameter with phase one at v₀. Weak connectivity makes the edge weight ratios determine every normalized phase from its root value.

**Definition 1.6 (Root evaluation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.multiplier`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.multiplier` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The multiplier c(q,r) is the phase of the normalized q-lift at r(v₀). The r-lift acts first.

**Theorem 1.7 (The normalized cocycle identity).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.normalized_cocycle`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.normalized_cocycle` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The values c(1,q) and c(q,1) are one. Evaluating the composition law on a third translate of the root gives c(q,r)c(qr,t) = c(r,t)c(q,rt).

**Theorem 1.8 (Exactness and the rational section).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.central_extension`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.central_extension` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The scalar embedding is injective and central, and its image is the kernel of the permutation projection, a surjective group homomorphism onto Q₀. The section is a set-theoretic right inverse to this group projection, takes the identity to the identity, and has phase one at v₀ for every label. Every lift is its normalized section value times its original root phase. The section satisfies s(q)s(r) = scalar(c(q,r))s(qr), so in the resulting coordinates (q,z)(r,y) = (qr,zy c(q,r)).

For m ≥ 2 with loopless support and weights nonzero exactly on the edges, `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.parametersEquiv` gives a bijective action of the weighted parameters onto the field automorphisms. The same action preserves multiplication by GroupAction.actionHom for the parameter group, so it identifies the two groups.

**Definition 1.9 (The scalar twist of a lift).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringLift`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringLift` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over a coefficient algebra, a labelled lift acts by the base-changed normalized parameter multiplied by the supplied scalar root.

**Theorem 1.10 (The law on a single ring factor).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_lift_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_lift_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Over every coefficient algebra and in positive arity, the product of scalar-twisted lifts has label qr and scalar zy times the image of c(q,r).

**Definition 1.11 (Row permutation).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.rowLabel`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.rowLabel` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The matrix row convention uses the inverse of the permutation acting on the two tagged copies.

**Theorem 1.12 (A unique label and scalar on a nonzero corner).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftable_corner`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftable_corner` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For the finite loopless family in arity at least two, each nonzero canonical permutation idempotent has a unique label in Q₀ and a unique scalar root in its corner ring. The corner action is the base-changed normalized lift of that label times the corner scalar. On both tagged copies its coefficients are units along the labelled permutation and vanish off its graph.

**Definition 1.13 (Idempotents and a scalar over a ring).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.RingPoints`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.RingPoints` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

A point consists of a complete orthogonal family of idempotents indexed by Q₀ and one scalar root in the coefficient ring. Its corner projections give one scalar on each piece, including the unique scalar in any zero factor.

**Definition 1.14 (The full ring-valued classification).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringPointsEquiv`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringPointsEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The labelled pieces assemble to a unique automorphism by summing each scalar-twisted action weighted by its idempotent. Conversely its canonical permutation idempotents vanish outside the liftable row labels, and the corner scalars glue to the unique global root. This applies to every commutative coefficient algebra, including nonreduced algebras and the zero ring.

**Definition 1.15 (Change of coefficient algebra).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringPointsMap`

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringPointsMap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Apply the ring map to each label idempotent and to the scalar root.

**Theorem 1.16 (Naturality on coordinates).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_points_basechange`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_points_basechange` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For every coefficient homomorphism, reconstruction on a transported vector equals transport of the original action. This gives entrywise base change on the natural basis.

**Theorem 1.17 (Multiplication on the common refinement).**

Lean statement: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_points_mul`

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_points_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For points (e,z) and (f,y), act by (f,y) first. At every vector and coordinate the composite is the sum over all ordered label pairs (q,r) of the action with label qr and scalar zy φ(c(q,r)), evaluated at that vector and coordinate and multiplied by e(q)f(r). The coefficient φ(c(q,r)) is the image of the field root under Mathlib's restrictRootsOfUnity.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedDigraphEvolutionAlgebra.parametersEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.RingPoints`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.central_extension`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftable`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftableQuotient`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.liftable_corner`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.multiplier`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.normalizedSection`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.normalized_cocycle`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.parametersGroup`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringLift`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringPointsEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ringPointsMap`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_lift_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_points_basechange`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.ring_points_mul`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.rowLabel`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedNormalizedAutomorphismCocycle.scalar`
- Dependency: [D5/S3/QuadraticForms/EvolutionAlgebras/WeightedPairedRationalDescent](WeightedPairedRationalDescent.md)
