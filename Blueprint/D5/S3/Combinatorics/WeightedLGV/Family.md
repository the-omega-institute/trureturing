# Signed Weighted LGV: Family

## Abstract

The tail swap right-multiplies the endpoint permutation by a transposition. Dependent sink casts restore the entire signed path family after two swaps.

**Theorem 1.1 (swapFirstAt swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_swapSignedFamilyAt` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the two paths produced by a family tail swap restores the first path, up to its required sink-label cast.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapFirstAt_swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.swapFirstAt ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i) ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j) (N.mem_swapSignedFamilyAt_left family i j hij x hxi hxj) (N.mem_swapSignedFamilyAt_right family i j hij x hxi hxj) = N.castSinkPath (N.swapRightSinkEq family i j) (N.swapFirstAt (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj) (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj) (N.mem_swapFirstAt_vertices (family.2 i) (family.2 j) hxi hxj) (N.mem_swapSecondAt_vertices (family.2 i) (family.2 j) hxi hxj)).

**Theorem 1.2 (swapSecondAt swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_swapSignedFamilyAt` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the two paths produced by a family tail swap restores the second path, up to its required sink-label cast.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapSecondAt_swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.swapSecondAt ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i) ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j) (N.mem_swapSignedFamilyAt_left family i j hij x hxi hxj) (N.mem_swapSignedFamilyAt_right family i j hij x hxi hxj) = N.castSinkPath (N.swapLeftSinkEq family i j) (N.swapSecondAt (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj) (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj) (N.mem_swapFirstAt_vertices (family.2 i) (family.2 j) hxi hxj) (N.mem_swapSecondAt_vertices (family.2 i) (family.2 j) hxi hxj)).

**Theorem 1.3 (swapSignedFamilyAt twice).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_twice` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the same two family tails twice at the same vertex restores the original signed path family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapSignedFamilyAt_twice [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : let swapped := N.swapSignedFamilyAt family i j hij x hxi hxj; N.swapSignedFamilyAt swapped i j hij x (N.mem_swapSignedFamilyAt_left family i j hij x hxi hxj) (N.mem_swapSignedFamilyAt_right family i j hij x hxi hxj) = family.

**Theorem 1.4 (vertices swapSignedFamilyAt of ne).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.vertices_swapSignedFamilyAt_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.vertices_swapSignedFamilyAt_of_ne` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The family swap preserves the complete vertex list away from its two chosen indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem vertices_swapSignedFamilyAt_of_ne [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hki : k ≠ i) (hkj : k ≠ j) : ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k).vertices = (family.2 k).vertices.

**Theorem 1.5 (mem original of mem swapSignedFamilyAt of rank lt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.mem_original_of_mem_swapSignedFamilyAt_of_rank_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.mem_original_of_mem_swapSignedFamilyAt_of_rank_lt` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex above the swap rank in a swapped family path already belonged to the corresponding original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem mem_original_of_mem_swapSignedFamilyAt_of_rank_lt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x y : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hy : y ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k).vertices) (hxy : N.rank x < N.rank y) : y ∈ (family.2 k).vertices.

**Theorem 1.6 (mem swapSignedFamilyAt iff of rank eq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_iff_of_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_iff_of_rank_eq` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the swap rank, membership in each indexed family path is unchanged.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem mem_swapSignedFamilyAt_iff_of_rank_eq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x y : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hrank : N.rank y = N.rank x) : y ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k).vertices ↔ y ∈ (family.2 k).vertices.

**Theorem 1.7 (familyWeight swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.familyWeight_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.familyWeight_swapSignedFamilyAt` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A family tail swap preserves its unsigned product weight.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem familyWeight_swapSignedFamilyAt [CommMonoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.familyWeight (N.swapSignedFamilyAt family i j hij x hxi hxj).2 = N.toFinitePathNetwork.familyWeight family.2.

**Theorem 1.8 (signedFamilyWeight swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.signedFamilyWeight_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.signedFamilyWeight_swapSignedFamilyAt` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A family tail swap negates the signed LGV weight.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem signedFamilyWeight_swapSignedFamilyAt [CommRing R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.signedFamilyWeight (N.swapSignedFamilyAt family i j hij x hxi hxj) = -N.toFinitePathNetwork.signedFamilyWeight family.

**Theorem 1.9 (not signedVertexDisjoint swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.not_signedVertexDisjoint_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.not_signedVertexDisjoint_swapSignedFamilyAt` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping at a common vertex produces another intersecting family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem not_signedVertexDisjoint_swapSignedFamilyAt [Monoid R] [DecidableEq V] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : ¬N.SignedVertexDisjoint (N.swapSignedFamilyAt family i j hij x hxi hxj).

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.familyWeight_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.mem_original_of_mem_swapSignedFamilyAt_of_rank_lt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_iff_of_rank_eq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.not_signedVertexDisjoint_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.signedFamilyWeight_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_twice`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.vertices_swapSignedFamilyAt_of_ne`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/FamilySupport](FamilySupport.md)
