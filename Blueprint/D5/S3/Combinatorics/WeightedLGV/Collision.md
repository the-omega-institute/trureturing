# Signed Weighted LGV: Collision

## Abstract

The canonical collision has maximum rank, then the least left and right indices. Its rank, indices and vertex are preserved by the tail swap. No ordering of the vertex type is imposed.

**Definition 1.1 (IsCollisionVertex).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.IsCollisionVertex`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.IsCollisionVertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex used by two paths of a signed family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def IsCollisionVertex [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (x : V) : Prop.

**Definition 1.2 (instDecidableIsCollisionVertex).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.instDecidableIsCollisionVertex`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.instDecidableIsCollisionVertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The indicated finite types give the displayed enumeration or decidability instance.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: instance instDecidableIsCollisionVertex [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) : DecidablePred (N.IsCollisionVertex family).

**Definition 1.3 (collisionVertices).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionVertices`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.collisionVertices` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The finite set of vertices at which a path family intersects.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def collisionVertices [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) : Finset V.

**Theorem 1.4 (mem collisionVertices).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.mem_collisionVertices`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.mem_collisionVertices` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex belongs to the finite collision set exactly when two distinct indexed family paths visit it.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (x : V) : x ∈ N.collisionVertices family ↔ N.IsCollisionVertex family x.

**Theorem 1.5 (exists collisionVertex iff not signedVertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.exists_collisionVertex_iff_not_signedVertexDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.exists_collisionVertex_iff_not_signedVertexDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A family is non-disjoint exactly when it has a collision vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem exists_collisionVertex_iff_not_signedVertexDisjoint [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) : (∃ x : V, N.IsCollisionVertex family x) ↔ ¬N.SignedVertexDisjoint family.

**Theorem 1.6 (collisionVertices nonempty of not signedVertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionVertices_nonempty_of_not_signedVertexDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.collisionVertices_nonempty_of_not_signedVertexDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A family that is not vertex-disjoint has a nonempty set of collision vertices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem collisionVertices_nonempty_of_not_signedVertexDisjoint [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : (N.collisionVertices family).Nonempty.

**Definition 1.7 (collisionRanks).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRanks`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRanks` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Ranks at which two paths in the family meet.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def collisionRanks [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) : Finset ℕ.

**Theorem 1.8 (collisionRanks nonempty of not signedVertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRanks_nonempty_of_not_signedVertexDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRanks_nonempty_of_not_signedVertexDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A family that is not vertex-disjoint has a nonempty set of collision ranks.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem collisionRanks_nonempty_of_not_signedVertexDisjoint [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : (N.collisionRanks family).Nonempty.

**Definition 1.9 (firstCollisionRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The largest rank at which two paths meet.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def firstCollisionRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : ℕ.

**Theorem 1.10 (firstCollisionRank mem).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected maximum collision rank belongs to the set of collision ranks.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionRank_mem [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionRank family hbad ∈ N.collisionRanks family.

**Theorem 1.11 (collisionRank le firstCollisionRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRank_le_firstCollisionRank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRank_le_firstCollisionRank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Every collision rank is at most the first collision rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem collisionRank_le_firstCollisionRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) {x : V} (hx : N.IsCollisionVertex family x) : N.rank x ≤ N.firstCollisionRank family hbad.

**Definition 1.12 (HasCollisionAtRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.HasCollisionAtRank`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.HasCollisionAtRank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Paths i < j meet at a vertex of rank r.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def HasCollisionAtRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (r : ℕ) (i j : Fin n) : Prop.

**Definition 1.13 (instDecidableHasCollisionAtRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.instDecidableHasCollisionAtRank`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.instDecidableHasCollisionAtRank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The indicated finite types give the displayed enumeration or decidability instance.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: instance instDecidableHasCollisionAtRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (r : ℕ) : Decidable (N.HasCollisionAtRank family r i j).

**Definition 1.14 (leftIndicesAtRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtRank`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtRank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Left indices participating in a collision at rank r.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def leftIndicesAtRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (r : ℕ) : Finset (Fin n).

**Definition 1.15 (rightIndicesAtRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtRank`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtRank` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Right indices meeting i at rank r.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def rightIndicesAtRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (r : ℕ) (i : Fin n) : Finset (Fin n).

**Theorem 1.16 (exists collision at firstRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.exists_collision_at_firstRank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.exists_collision_at_firstRank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The maximum collision rank is attained by a collision of two indexed paths.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem exists_collision_at_firstRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : ∃ i j, N.HasCollisionAtRank family (N.firstCollisionRank family hbad) i j.

**Theorem 1.17 (leftIndicesAtFirstRank nonempty).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtFirstRank_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtFirstRank_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the maximum collision rank, at least one left path index participates in a collision.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem leftIndicesAtFirstRank_nonempty [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : (N.leftIndicesAtRank family (N.firstCollisionRank family hbad)).Nonempty.

**Definition 1.18 (firstCollisionLeft).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The least left index in a collision of maximum rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def firstCollisionLeft [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : Fin n.

**Theorem 1.19 (firstCollisionLeft mem).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected least left index participates in a collision at the maximum collision rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionLeft_mem [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionLeft family hbad ∈ N.leftIndicesAtRank family (N.firstCollisionRank family hbad).

**Theorem 1.20 (rightIndicesAtFirstRank nonempty).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtFirstRank_nonempty`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtFirstRank_nonempty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the maximum collision rank, at least one right path index meets the selected left path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem rightIndicesAtFirstRank_nonempty [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : (N.rightIndicesAtRank family (N.firstCollisionRank family hbad) (N.firstCollisionLeft family hbad)).Nonempty.

**Definition 1.21 (firstCollisionRight).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The least right index meeting the selected left path at maximum rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def firstCollisionRight [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : Fin n.

**Theorem 1.22 (firstCollisionRight mem).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight_mem`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight_mem` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected least right index meets the selected left path at the maximum collision rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionRight_mem [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionRight family hbad ∈ N.rightIndicesAtRank family (N.firstCollisionRank family hbad) (N.firstCollisionLeft family hbad).

**Theorem 1.23 (firstCollision hasCollisionAtRank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollision_hasCollisionAtRank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollision_hasCollisionAtRank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected left and right indices have a collision at the selected maximum rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollision_hasCollisionAtRank [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.HasCollisionAtRank family (N.firstCollisionRank family hbad) (N.firstCollisionLeft family hbad) (N.firstCollisionRight family hbad).

**Definition 1.24 (firstCollisionVertex).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The unique vertex at the selected rank on the selected two paths.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def firstCollisionVertex [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : V.

**Theorem 1.25 (firstCollisionLeft lt right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_lt_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_lt_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected left collision index is strictly smaller than the selected right index.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionLeft_lt_right [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionLeft family hbad < N.firstCollisionRight family hbad.

**Theorem 1.26 (firstCollisionVertex spec).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_spec`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected collision vertex has the maximum collision rank and lies on both selected paths.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionVertex_spec [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.rank (N.firstCollisionVertex family hbad) = N.firstCollisionRank family hbad ∧ N.firstCollisionVertex family hbad ∈ (family.2 (N.firstCollisionLeft family hbad)).vertices ∧ N.firstCollisionVertex family hbad ∈ (family.2 (N.firstCollisionRight family hbad)).vertices.

**Theorem 1.27 (hasCollisionAtRank swapSignedFamilyAt iff).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.hasCollisionAtRank_swapSignedFamilyAt_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.hasCollisionAtRank_swapSignedFamilyAt_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping at a collision of rank r preserves every collision predicate at that same rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem hasCollisionAtRank_swapSignedFamilyAt_iff [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (r : ℕ) (hxrank : N.rank x = r) (a b : Fin n) : N.HasCollisionAtRank (N.swapSignedFamilyAt family i j hij x hxi hxj) r a b ↔ N.HasCollisionAtRank family r a b.

**Theorem 1.28 (leftIndicesAtRank swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtRank_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtRank_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping at a collision preserves the set of left indices participating in collisions at that rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem leftIndicesAtRank_swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (r : ℕ) (hxrank : N.rank x = r) : N.leftIndicesAtRank (N.swapSignedFamilyAt family i j hij x hxi hxj) r = N.leftIndicesAtRank family r.

**Theorem 1.29 (rightIndicesAtRank swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtRank_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtRank_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping at a collision preserves the relevant set of right indices at that rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem rightIndicesAtRank_swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (r : ℕ) (hxrank : N.rank x = r) (a : Fin n) : N.rightIndicesAtRank (N.swapSignedFamilyAt family i j hij x hxi hxj) r a = N.rightIndicesAtRank family r a.

**Theorem 1.30 (collisionRank le of swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRank_le_of_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRank_le_of_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A swap at a collision of maximal rank creates no collision of larger rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem collisionRank_le_of_swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hmax : ∀ {y : V}, N.IsCollisionVertex family y → N.rank y ≤ N.rank x) {y : V} (hy : N.IsCollisionVertex (N.swapSignedFamilyAt family i j hij x hxi hxj) y) : N.rank y ≤ N.rank x.

**Theorem 1.31 (firstCollisionVertex rank).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_rank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_rank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected collision vertex has the selected maximum collision rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.rank (N.firstCollisionVertex family hbad) = N.firstCollisionRank family hbad.

**Theorem 1.32 (firstCollisionVertex mem left).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_mem_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_mem_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected collision vertex belongs to the complete vertex list of the selected left path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionVertex_mem_left [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionVertex family hbad ∈ (family.2 (N.firstCollisionLeft family hbad)).vertices.

**Theorem 1.33 (firstCollisionVertex mem right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_mem_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_mem_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The selected collision vertex belongs to the complete vertex list of the selected right path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionVertex_mem_right [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionVertex family hbad ∈ (family.2 (N.firstCollisionRight family hbad)).vertices.

**Definition 1.34 (swapAtFirstCollision).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.swapAtFirstCollision`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Collision.swapAtFirstCollision` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swap the two tails at the canonical first collision.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def swapAtFirstCollision [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.toFinitePathNetwork.SignedPathFamily.

**Theorem 1.35 (swapAtFirstCollision not signedVertexDisjoint).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.swapAtFirstCollision_not_signedVertexDisjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.swapAtFirstCollision_not_signedVertexDisjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical first-collision swap produces another family that is not vertex-disjoint.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapAtFirstCollision_not_signedVertexDisjoint [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : ¬N.SignedVertexDisjoint (N.swapAtFirstCollision family hbad).

**Theorem 1.36 (firstCollisionRank swapAtFirstCollision).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank_swapAtFirstCollision`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank_swapAtFirstCollision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical tail swap preserves the maximum collision rank.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionRank_swapAtFirstCollision [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionRank (N.swapAtFirstCollision family hbad) (N.swapAtFirstCollision_not_signedVertexDisjoint family hbad) = N.firstCollisionRank family hbad.

**Theorem 1.37 (firstCollisionLeft swapAtFirstCollision).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_swapAtFirstCollision`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_swapAtFirstCollision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical tail swap preserves the selected left path index.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionLeft_swapAtFirstCollision [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionLeft (N.swapAtFirstCollision family hbad) (N.swapAtFirstCollision_not_signedVertexDisjoint family hbad) = N.firstCollisionLeft family hbad.

**Theorem 1.38 (firstCollisionRight swapAtFirstCollision).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight_swapAtFirstCollision`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight_swapAtFirstCollision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical tail swap preserves the selected right path index.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionRight_swapAtFirstCollision [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionRight (N.swapAtFirstCollision family hbad) (N.swapAtFirstCollision_not_signedVertexDisjoint family hbad) = N.firstCollisionRight family hbad.

**Theorem 1.39 (firstCollisionVertex swapAtFirstCollision).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_swapAtFirstCollision`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_swapAtFirstCollision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The canonical tail swap preserves the selected collision vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V] [DecidableEq V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem firstCollisionVertex_swapAtFirstCollision [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (hbad : ¬N.SignedVertexDisjoint family) : N.firstCollisionVertex (N.swapAtFirstCollision family hbad) (N.swapAtFirstCollision_not_signedVertexDisjoint family hbad) = N.firstCollisionVertex family hbad.

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.HasCollisionAtRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.IsCollisionVertex`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRank_le_firstCollisionRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRank_le_of_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRanks`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionRanks_nonempty_of_not_signedVertexDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionVertices`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.collisionVertices_nonempty_of_not_signedVertexDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.exists_collisionVertex_iff_not_signedVertexDisjoint`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.exists_collision_at_firstRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_lt_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_mem`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionLeft_swapAtFirstCollision`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank_mem`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRank_swapAtFirstCollision`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight_mem`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionRight_swapAtFirstCollision`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_mem_left`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_mem_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_rank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_spec`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollisionVertex_swapAtFirstCollision`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.firstCollision_hasCollisionAtRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.hasCollisionAtRank_swapSignedFamilyAt_iff`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.instDecidableHasCollisionAtRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.instDecidableIsCollisionVertex`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtFirstRank_nonempty`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.leftIndicesAtRank_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.mem_collisionVertices`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtFirstRank_nonempty`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtRank`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.rightIndicesAtRank_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.swapAtFirstCollision`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Collision.swapAtFirstCollision_not_signedVertexDisjoint`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Family](Family.md)
