# Signed Weighted LGV: Family support

## Abstract

Sink-label casts preserve the underlying path data. The family tail swap exchanges two suffixes, and its component identities describe the resulting paths, weights and vertex membership.

**Definition 1.1 (castSinkPath).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.castSinkPath`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/FamilySupport.castSinkPath` (`✓ std3`).

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Change only the sink label of a quiver path along an equality of designated sink indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: @[reducible] def castSinkPath (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : Quiver.Path (N.source i) (N.sink k).

**Theorem 1.2 (castSinkPath heq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.castSinkPath_heq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.castSinkPath_heq` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Transport along a sink-label equality is heterogeneously equal to the original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in theorem castSinkPath_heq (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : N.castSinkPath h p ≍ p.

**Theorem 1.3 (weight castSinkPath).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.weight_castSinkPath`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.weight_castSinkPath` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Transporting a sink label preserves the product of arrow weights.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in @[simp] theorem weight_castSinkPath [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : Quiver.Path.weight N.edgeWeight (N.castSinkPath h p) = Quiver.Path.weight N.edgeWeight p.

**Theorem 1.4 (vertices castSinkPath).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.vertices_castSinkPath`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.vertices_castSinkPath` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Transporting a sink label preserves the complete list of visited vertices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in @[simp] theorem vertices_castSinkPath (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : (N.castSinkPath h p).vertices = p.vertices.

**Theorem 1.5 (swapFirstAt castSinkPaths).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapFirstAt_castSinkPaths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapFirstAt_castSinkPaths` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Tail swapping commutes with changing the two sink labels.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapFirstAt_castSinkPaths (N : RankedQuiverNetwork R V (Fin n)) {s t t' u v v' : Fin n} {z : V} (ht : t = t') (hv : v = v') (p : Quiver.Path (N.source s) (N.sink t)) (q : Quiver.Path (N.source u) (N.sink v)) (hzp : z ∈ p.vertices) (hzq : z ∈ q.vertices) (hzp' : z ∈ (N.castSinkPath ht p).vertices) (hzq' : z ∈ (N.castSinkPath hv q).vertices) : N.swapFirstAt (N.castSinkPath ht p) (N.castSinkPath hv q) hzp' hzq' = N.castSinkPath hv (N.swapFirstAt p q hzp hzq).

**Theorem 1.6 (swapSecondAt castSinkPaths).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSecondAt_castSinkPaths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSecondAt_castSinkPaths` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The second tail-swap operation commutes with transporting the two sink labels.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in theorem swapSecondAt_castSinkPaths (N : RankedQuiverNetwork R V (Fin n)) {s t t' u v v' : Fin n} {z : V} (ht : t = t') (hv : v = v') (p : Quiver.Path (N.source s) (N.sink t)) (q : Quiver.Path (N.source u) (N.sink v)) (hzp : z ∈ p.vertices) (hzq : z ∈ q.vertices) (hzp' : z ∈ (N.castSinkPath ht p).vertices) (hzq' : z ∈ (N.castSinkPath hv q).vertices) : N.swapSecondAt (N.castSinkPath ht p) (N.castSinkPath hv q) hzp' hzq' = N.castSinkPath ht (N.swapSecondAt p q hzp hzq).

**Theorem 1.7 (swapLeftSinkEq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapLeftSinkEq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapLeftSinkEq` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The sink-label equality used by the left branch of a family swap.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapLeftSinkEq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) : family.1 j = (family.1 * Equiv.swap i j) i.

**Theorem 1.8 (swapRightSinkEq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapRightSinkEq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapRightSinkEq` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The sink-label equality used by the right branch of a family swap.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapRightSinkEq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) : family.1 i = (family.1 * Equiv.swap i j) j.

**Theorem 1.9 (swapOtherSinkEq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapOtherSinkEq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapOtherSinkEq` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Away from the swapped indices, the sink label is unchanged.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapOtherSinkEq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : family.1 k = (family.1 * Equiv.swap i j) k.

**Definition 1.10 (swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt` (`✓ std3`).

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swap two tails in a signed path family at a specified common vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: @[reducible] def swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (_hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.SignedPathFamily.

**Theorem 1.11 (swapSignedFamilyAt perm).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_perm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_perm` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The family tail swap changes the endpoint permutation by right multiplication with the transposition of the two chosen indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: @[simp] theorem swapSignedFamilyAt_perm [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : (N.swapSignedFamilyAt family i j hij x hxi hxj).1 = family.1 * Equiv.swap i j.

**Theorem 1.12 (swapSignedFamilyAt path left).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_left` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the left index, the swapped family uses the first tail-swapped path with its sink label transported.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapSignedFamilyAt_path_left [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : (N.swapSignedFamilyAt family i j hij x hxi hxj).2 i = N.castSinkPath (N.swapLeftSinkEq family i j) (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.13 (swapSignedFamilyAt path right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_right` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the right index, the swapped family uses the second tail-swapped path with its sink label transported.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapSignedFamilyAt_path_right [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : (N.swapSignedFamilyAt family i j hij x hxi hxj).2 j = N.castSinkPath (N.swapRightSinkEq family i j) (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.14 (swapSignedFamilyAt path of ne).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_of_ne` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Away from both chosen indices, the swapped family retains the original path with its sink label transported.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapSignedFamilyAt_path_of_ne [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hki : k ≠ i) (hkj : k ≠ j) : (N.swapSignedFamilyAt family i j hij x hxi hxj).2 k = N.castSinkPath (N.swapOtherSinkEq family i j k hki hkj) (family.2 k).

**Theorem 1.15 (swapSignedFamilyAt weight left).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_left` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the left index, the swapped family path has the weight of the first tail-swapped path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: @[simp] theorem swapSignedFamilyAt_weight_left [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.weight ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i) = Quiver.Path.weight N.edgeWeight (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.16 (swapSignedFamilyAt weight right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_right` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the right index, the swapped family path has the weight of the second tail-swapped path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: @[simp] theorem swapSignedFamilyAt_weight_right [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.weight ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j) = Quiver.Path.weight N.edgeWeight (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.17 (swapSignedFamilyAt weight of ne).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_of_ne` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The family swap preserves each path weight away from its two chosen indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem swapSignedFamilyAt_weight_of_ne [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hki : k ≠ i) (hkj : k ≠ j) : N.toFinitePathNetwork.weight ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k) = N.toFinitePathNetwork.weight (family.2 k).

**Theorem 1.18 (mem swapSignedFamilyAt left).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.mem_swapSignedFamilyAt_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.mem_swapSignedFamilyAt_left` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The common swap vertex remains on the left indexed path of the swapped family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem mem_swapSignedFamilyAt_left [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : x ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i).vertices.

**Theorem 1.19 (mem swapSignedFamilyAt right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.mem_swapSignedFamilyAt_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/FamilySupport.mem_swapSignedFamilyAt_right` (`✓ std3`). ∎

*Citation.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The common swap vertex remains on the right indexed path of the swapped family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The exact source declaration telescope is: theorem mem_swapSignedFamilyAt_right [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : x ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j).vertices.

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.castSinkPath`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.castSinkPath_heq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.mem_swapSignedFamilyAt_left`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.mem_swapSignedFamilyAt_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapFirstAt_castSinkPaths`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapLeftSinkEq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapOtherSinkEq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapRightSinkEq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSecondAt_castSinkPaths`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_left`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_of_ne`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_path_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_perm`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_left`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_of_ne`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.swapSignedFamilyAt_weight_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.vertices_castSinkPath`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/FamilySupport.weight_castSinkPath`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Split](Split.md)
