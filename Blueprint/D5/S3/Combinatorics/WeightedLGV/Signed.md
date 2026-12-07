# Signed Weighted LGV: Signed

## Abstract

For every finite vertex type with finite hom types, every n including zero, every supplied strictly rank-decreasing quiver and every commutative ring of edge weights, the determinant of the matrix summing all actual paths equals the sum of signed weights of endpoint-inclusive vertex-disjoint families. Repeated endpoints, parallel arrows, trivial paths, zero weights and the zero ring remain in scope. The proof uses the concrete canonical tail swap, not an assumed cancellation certificate. No rank-existence correspondence for all finite DAGs is asserted.

**Definition 1.1 (firstCollisionSwap).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Signed.firstCollisionSwap`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Signed.firstCollisionSwap` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical involution on intersecting signed path families.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def firstCollisionSwap [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) : {family : N.toFinitePathNetwork.SignedPathFamily // ¬N.SignedVertexDisjoint family} → {family : N.toFinitePathNetwork.SignedPathFamily // ¬N.SignedVertexDisjoint family}.

**Theorem 1.2 (signedFamilyWeight swapAtFirstCollision).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Signed.signedFamilyWeight_swapAtFirstCollision`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Signed.signedFamilyWeight_swapAtFirstCollision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Over a commutative ring, the canonical first-collision swap negates the signed family weight.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem signedFamilyWeight_swapAtFirstCollision [CommRing R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.toFinitePathNetwork.signedFamilyWeight (N.swapAtFirstCollision family hbad) = -N.toFinitePathNetwork.signedFamilyWeight family.

**Theorem 1.3 (swapAtFirstCollision twice).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Signed.swapAtFirstCollision_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Signed.swapAtFirstCollision_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Applying the canonical first-collision swap twice recovers the original signed family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapAtFirstCollision_twice [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.swapAtFirstCollision (N.swapAtFirstCollision family hbad) (N.swapAtFirstCollision_not_signedVertexDisjoint family hbad) = family.

**Theorem 1.4 (swapAtFirstCollision ne).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Signed.swapAtFirstCollision_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Signed.swapAtFirstCollision_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical first-collision swap has no fixed signed family in its intersecting domain.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapAtFirstCollision_ne [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.swapAtFirstCollision family hbad ≠ family.

**Theorem 1.5 (firstCollisionSwap involutive).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Signed.firstCollisionSwap_involutive`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Signed.firstCollisionSwap_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The bundled map on intersecting signed families is an involution.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionSwap_involutive [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (b : {family : N.toFinitePathNetwork.SignedPathFamily // ¬N.SignedVertexDisjoint family}) : N.firstCollisionSwap (N.firstCollisionSwap b) = b.

**Theorem 1.6 (det pathMatrix eq sum signedVertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Signed.det_pathMatrix_eq_sum_signedVertexDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Signed.det_pathMatrix_eq_sum_signedVertexDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Let n be any natural number, V any finite quiver vertex type with decidable equality and finite arrow types, and R any commutative ring. Let N supply arbitrary source and sink maps Fin n → V, a natural rank strictly decreasing on every arrow, and arbitrary R-valued arrow weights. Set M(i,j) to the sum of the products of arrow weights over every actual path from source i to sink j, giving a trivial path weight one. A signed family consists of a permutation σ of Fin n and a path from source i to sink σ(i) for each i; its weight is sign(σ) acting on the product of the path weights. Sum over exactly those families whose complete vertex sets, including both endpoints, are pairwise disjoint. Then det(M) equals this signed sum. This includes n = 0, the zero ring, parallel arrows, repeated endpoints, trivial paths and vanishing weights; no positivity, integral-domain, nontrivial-ring, endpoint-injectivity or crossing hypothesis is assumed.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem det_pathMatrix_eq_sum_signedVertexDisjoint [CommRing R] (N : RankedQuiverNetwork R V (Fin n)) : Matrix.det N.pathMatrix = ∑ family : {family : N.toFinitePathNetwork.SignedPathFamily // N.SignedVertexDisjoint family}, N.toFinitePathNetwork.signedFamilyWeight family.1.

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Signed.det_pathMatrix_eq_sum_signedVertexDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Signed.firstCollisionSwap`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Signed.firstCollisionSwap_involutive`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Signed.signedFamilyWeight_swapAtFirstCollision`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Signed.swapAtFirstCollision_ne`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Signed.swapAtFirstCollision_twice`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Collision](Collision.md)
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Determinant](Determinant.md)
