# Signed Weighted LGV: Family

## Abstract

The tail swap right-multiplies the endpoint permutation by a transposition. Dependent sink casts restore the entire signed path family after two swaps.

**Definition 1.1 (castSinkPath).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Change only the sink label of a quiver path along an equality of designated sink indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: def castSinkPath (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : Quiver.Path (N.source i) (N.sink k).

**Theorem 1.2 (castSinkPath rfl).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath_rfl`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath_rfl` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Transport along reflexive sink-label equality returns the original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem castSinkPath_rfl (N : RankedQuiverNetwork R V (Fin n)) {i j : Fin n} (p : Quiver.Path (N.source i) (N.sink j)) : N.castSinkPath rfl p = p.

**Theorem 1.3 (castSinkPath heq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath_heq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath_heq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Transport along a sink-label equality is heterogeneously equal to the original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem castSinkPath_heq (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : N.castSinkPath h p ≍ p.

**Theorem 1.4 (weight castSinkPath).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.weight_castSinkPath`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.weight_castSinkPath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Transporting a sink label preserves the product of arrow weights.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : Quiver.Path.weight N.edgeWeight (N.castSinkPath h p) = Quiver.Path.weight N.edgeWeight p.

**Theorem 1.5 (vertices castSinkPath).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.vertices_castSinkPath`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.vertices_castSinkPath` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Transporting a sink label preserves the complete list of visited vertices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem vertices_castSinkPath (N : RankedQuiverNetwork R V (Fin n)) {i j k : Fin n} (h : j = k) (p : Quiver.Path (N.source i) (N.sink j)) : (N.castSinkPath h p).vertices = p.vertices.

**Theorem 1.6 (swapFirstAt castSinkPaths).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_castSinkPaths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_castSinkPaths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Tail swapping commutes with changing the two sink labels.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapFirstAt_castSinkPaths (N : RankedQuiverNetwork R V (Fin n)) {s t t' u v v' : Fin n} {z : V} (ht : t = t') (hv : v = v') (p : Quiver.Path (N.source s) (N.sink t)) (q : Quiver.Path (N.source u) (N.sink v)) (hzp : z ∈ p.vertices) (hzq : z ∈ q.vertices) (hzp' : z ∈ (N.castSinkPath ht p).vertices) (hzq' : z ∈ (N.castSinkPath hv q).vertices) : N.swapFirstAt (N.castSinkPath ht p) (N.castSinkPath hv q) hzp' hzq' = N.castSinkPath hv (N.swapFirstAt p q hzp hzq).

**Theorem 1.7 (swapSecondAt castSinkPaths).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_castSinkPaths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_castSinkPaths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The second tail-swap operation commutes with transporting the two sink labels.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSecondAt_castSinkPaths (N : RankedQuiverNetwork R V (Fin n)) {s t t' u v v' : Fin n} {z : V} (ht : t = t') (hv : v = v') (p : Quiver.Path (N.source s) (N.sink t)) (q : Quiver.Path (N.source u) (N.sink v)) (hzp : z ∈ p.vertices) (hzq : z ∈ q.vertices) (hzp' : z ∈ (N.castSinkPath ht p).vertices) (hzq' : z ∈ (N.castSinkPath hv q).vertices) : N.swapSecondAt (N.castSinkPath ht p) (N.castSinkPath hv q) hzp' hzq' = N.castSinkPath ht (N.swapSecondAt p q hzp hzq).

**Theorem 1.8 (swapLeftSinkEq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapLeftSinkEq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapLeftSinkEq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The sink-label equality used by the left branch of a family swap.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapLeftSinkEq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) : family.1 j = (family.1 * Equiv.swap i j) i.

**Theorem 1.9 (swapRightSinkEq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapRightSinkEq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapRightSinkEq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The sink-label equality used by the right branch of a family swap.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapRightSinkEq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) : family.1 i = (family.1 * Equiv.swap i j) j.

**Theorem 1.10 (swapOtherSinkEq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapOtherSinkEq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapOtherSinkEq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Away from the swapped indices, the sink label is unchanged.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapOtherSinkEq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : family.1 k = (family.1 * Equiv.swap i j) k.

**Definition 1.11 (swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt`

*Formalization.* `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swap two tails in a signed path family at a specified common vertex.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The declaration has signature: (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (_hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.SignedPathFamily.

**Theorem 1.12 (swapSignedFamilyAt perm).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_perm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_perm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The family tail swap changes the endpoint permutation by right multiplication with the transposition of the two chosen indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : (N.swapSignedFamilyAt family i j hij x hxi hxj).1 = family.1 * Equiv.swap i j.

**Theorem 1.13 (swapSignedFamilyAt path left).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the left index, the swapped family uses the first tail-swapped path with its sink label transported.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSignedFamilyAt_path_left [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : (N.swapSignedFamilyAt family i j hij x hxi hxj).2 i = N.castSinkPath (N.swapLeftSinkEq family i j) (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.14 (swapSignedFamilyAt path right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the right index, the swapped family uses the second tail-swapped path with its sink label transported.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSignedFamilyAt_path_right [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : (N.swapSignedFamilyAt family i j hij x hxi hxj).2 j = N.castSinkPath (N.swapRightSinkEq family i j) (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.15 (swapSignedFamilyAt path of ne).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_of_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Away from both chosen indices, the swapped family retains the original path with its sink label transported.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSignedFamilyAt_path_of_ne [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hki : k ≠ i) (hkj : k ≠ j) : (N.swapSignedFamilyAt family i j hij x hxi hxj).2 k = N.castSinkPath (N.swapOtherSinkEq family i j k hki hkj) (family.2 k).

**Theorem 1.16 (swapSignedFamilyAt weight left).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the left index, the swapped family path has the weight of the first tail-swapped path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.weight ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i) = Quiver.Path.weight N.edgeWeight (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.17 (swapSignedFamilyAt weight right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the right index, the swapped family path has the weight of the second tail-swapped path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.weight ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j) = Quiver.Path.weight N.edgeWeight (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj).

**Theorem 1.18 (swapSignedFamilyAt weight of ne).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_of_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The family swap preserves each path weight away from its two chosen indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSignedFamilyAt_weight_of_ne [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hki : k ≠ i) (hkj : k ≠ j) : N.toFinitePathNetwork.weight ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k) = N.toFinitePathNetwork.weight (family.2 k).

**Theorem 1.19 (mem swapSignedFamilyAt left).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_left`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_left` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The common swap vertex remains on the left indexed path of the swapped family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_swapSignedFamilyAt_left [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : x ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i).vertices.

**Theorem 1.20 (mem swapSignedFamilyAt right).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_right`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_right` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The common swap vertex remains on the right indexed path of the swapped family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_swapSignedFamilyAt_right [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : x ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j).vertices.

**Theorem 1.21 (swapFirstAt swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the two paths produced by a family tail swap restores the first path, up to its required sink-label cast.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapFirstAt_swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.swapFirstAt ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i) ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j) (N.mem_swapSignedFamilyAt_left family i j hij x hxi hxj) (N.mem_swapSignedFamilyAt_right family i j hij x hxi hxj) = N.castSinkPath (N.swapRightSinkEq family i j) (N.swapFirstAt (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj) (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj) (N.mem_swapFirstAt_vertices (family.2 i) (family.2 j) hxi hxj) (N.mem_swapSecondAt_vertices (family.2 i) (family.2 j) hxi hxj)).

**Theorem 1.22 (swapSecondAt swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the two paths produced by a family tail swap restores the second path, up to its required sink-label cast.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSecondAt_swapSignedFamilyAt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.swapSecondAt ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i) ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j) (N.mem_swapSignedFamilyAt_left family i j hij x hxi hxj) (N.mem_swapSignedFamilyAt_right family i j hij x hxi hxj) = N.castSinkPath (N.swapLeftSinkEq family i j) (N.swapSecondAt (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj) (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj) (N.mem_swapFirstAt_vertices (family.2 i) (family.2 j) hxi hxj) (N.mem_swapSecondAt_vertices (family.2 i) (family.2 j) hxi hxj)).

**Theorem 1.23 (swapSignedFamilyAt twice).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_twice`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_twice` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping the same two family tails twice at the same vertex restores the original signed path family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem swapSignedFamilyAt_twice [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : let swapped.

**Theorem 1.24 (vertices swapSignedFamilyAt of ne).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.vertices_swapSignedFamilyAt_of_ne`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.vertices_swapSignedFamilyAt_of_ne` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

The family swap preserves the complete vertex list away from its two chosen indices.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem vertices_swapSignedFamilyAt_of_ne [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hki : k ≠ i) (hkj : k ≠ j) : ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k).vertices = (family.2 k).vertices.

**Theorem 1.25 (mem original of mem swapSignedFamilyAt of rank lt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.mem_original_of_mem_swapSignedFamilyAt_of_rank_lt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.mem_original_of_mem_swapSignedFamilyAt_of_rank_lt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A vertex above the swap rank in a swapped family path already belonged to the corresponding original path.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_original_of_mem_swapSignedFamilyAt_of_rank_lt [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x y : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hy : y ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k).vertices) (hxy : N.rank x < N.rank y) : y ∈ (family.2 k).vertices.

**Theorem 1.26 (mem swapSignedFamilyAt iff of rank eq).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_iff_of_rank_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_iff_of_rank_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

At the swap rank, membership in each indexed family path is unchanged.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem mem_swapSignedFamilyAt_iff_of_rank_eq [Monoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j k : Fin n) (hij : i ≠ j) (x y : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) (hrank : N.rank y = N.rank x) : y ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k).vertices ↔ y ∈ (family.2 k).vertices.

**Theorem 1.27 (familyWeight swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.familyWeight_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.familyWeight_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A family tail swap preserves its unsigned product weight.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem familyWeight_swapSignedFamilyAt [CommMonoid R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.familyWeight (N.swapSignedFamilyAt family i j hij x hxi hxj).2 = N.toFinitePathNetwork.familyWeight family.2.

**Theorem 1.28 (signedFamilyWeight swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.signedFamilyWeight_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.signedFamilyWeight_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

A family tail swap negates the signed LGV weight.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem signedFamilyWeight_swapSignedFamilyAt [CommRing R] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : N.toFinitePathNetwork.signedFamilyWeight (N.swapSignedFamilyAt family i j hij x hxi hxj) = -N.toFinitePathNetwork.signedFamilyWeight family.

**Theorem 1.29 (not signedVertexDisjoint swapSignedFamilyAt).**

Lean statement: `D5/S3/Combinatorics/WeightedLGV/Family.not_signedVertexDisjoint_swapSignedFamilyAt`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/WeightedLGV/Family.not_signedVertexDisjoint_swapSignedFamilyAt` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Per Alexandersson (2026). *LeanLGV: signed weighted Lindström–Gessel–Viennot for ranked quivers*. URL: <https://github.com/PerAlexandersson/LeanLGV/tree/8a93de012a16f3429a28a7e54e13d693cfeb74e1>.

*Commentary.*

Swapping at a common vertex produces another intersecting family.

All universe levels are arbitrary. Names are interpreted in LGV.RankedQuiverNetwork. Section notation: variable {R : Type u} {V : Type v} {n : ℕ}; variable [Quiver V] [Fintype V]; variable [∀ a b : V, Fintype (a ⟶ b)]. Section variables and instances are included only where the displayed declaration depends on them; its parameters are universally quantified and its type classes are assumed. The proposition is: theorem not_signedVertexDisjoint_swapSignedFamilyAt [Monoid R] [DecidableEq V] (N : RankedQuiverNetwork R V (Fin n)) (family : N.toFinitePathNetwork.SignedPathFamily) (i j : Fin n) (hij : i ≠ j) (x : V) (hxi : x ∈ (family.2 i).vertices) (hxj : x ∈ (family.2 j).vertices) : ¬N.SignedVertexDisjoint (N.swapSignedFamilyAt family i j hij x hxi hxj).

## References

- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath_heq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.castSinkPath_rfl`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.familyWeight_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.mem_original_of_mem_swapSignedFamilyAt_of_rank_lt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_iff_of_rank_eq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_left`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.mem_swapSignedFamilyAt_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.not_signedVertexDisjoint_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.signedFamilyWeight_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_castSinkPaths`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapFirstAt_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapLeftSinkEq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapOtherSinkEq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapRightSinkEq`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_castSinkPaths`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSecondAt_swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_left`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_of_ne`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_path_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_perm`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_twice`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_left`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_of_ne`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.swapSignedFamilyAt_weight_right`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.vertices_castSinkPath`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.vertices_swapSignedFamilyAt_of_ne`
- Truth anchor: `D5/S3/Combinatorics/WeightedLGV/Family.weight_castSinkPath`
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Split](Split.md)
