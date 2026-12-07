/- GID: D5/S3/Combinatorics/WeightedLGV/FamilySupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/WeightedLGV/FamilySupport
   mirror-E: none(waiver:source-equivalent-ranked-quiver-lgv)
   anchors: [alexandersson2026leanlgv]
   utility: none
   digest: Source-equivalent concrete signed weighted LGV proof closure for finite ranked quivers. -/

/-
Copyright (c) 2026 Per Alexandersson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Per Alexandersson

Modified for trureturing: source-equivalent adoption of the selected signed
ranked-quiver proof closure; receiving import/module ownership, selected scope
and synchronous elaboration. Mathematical statements and proof bodies are preserved.
Source: PerAlexandersson/LeanLGV, commit
8a93de012a16f3429a28a7e54e13d693cfeb74e1.
Full supplier license: docs/reports/lgv-suppliers/LeanLGV-LICENSE.txt.
-/


import D5.S3.Combinatorics.WeightedLGV.Split
import Mathlib.Combinatorics.Quiver.Cast

set_option Elab.async false

/-!
# Components of tail swaps in quiver path families

This file defines the family tail swap, its dependent sink casts, and the
component path, weight and vertex-membership identities.
-/



namespace LGV

open Quiver
open scoped BigOperators

noncomputable section

universe u v

namespace RankedQuiverNetwork

variable {R : Type u} {V : Type v} {n : ℕ}
variable [Quiver V] [Fintype V]
variable [∀ a b : V, Fintype (a ⟶ b)]

/-- Change only the sink label of a quiver path along an equality of designated
sink indices. -/
@[reducible] def castSinkPath (N : RankedQuiverNetwork R V (Fin n))
    {i j k : Fin n} (h : j = k)
    (p : Quiver.Path (N.source i) (N.sink j)) :
    Quiver.Path (N.source i) (N.sink k) :=
  p.cast rfl (congrArg N.sink h)

omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in
omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in
theorem castSinkPath_heq
    (N : RankedQuiverNetwork R V (Fin n))
    {i j k : Fin n} (h : j = k)
    (p : Quiver.Path (N.source i) (N.sink j)) :
    N.castSinkPath h p ≍ p :=
  Quiver.Path.cast_heq rfl (congrArg N.sink h) p

omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in
@[simp] theorem weight_castSinkPath [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    {i j k : Fin n} (h : j = k)
    (p : Quiver.Path (N.source i) (N.sink j)) :
    Quiver.Path.weight N.edgeWeight (N.castSinkPath h p) =
      Quiver.Path.weight N.edgeWeight p := by
  subst k
  simp [castSinkPath]

omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in
@[simp] theorem vertices_castSinkPath
    (N : RankedQuiverNetwork R V (Fin n))
    {i j k : Fin n} (h : j = k)
    (p : Quiver.Path (N.source i) (N.sink j)) :
    (N.castSinkPath h p).vertices = p.vertices := by
  subst k
  simp [castSinkPath]

omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in
/-- Tail swapping commutes with changing the two sink labels. -/
theorem swapFirstAt_castSinkPaths
    (N : RankedQuiverNetwork R V (Fin n))
    {s t t' u v v' : Fin n} {z : V}
    (ht : t = t') (hv : v = v')
    (p : Quiver.Path (N.source s) (N.sink t))
    (q : Quiver.Path (N.source u) (N.sink v))
    (hzp : z ∈ p.vertices) (hzq : z ∈ q.vertices)
    (hzp' : z ∈ (N.castSinkPath ht p).vertices)
    (hzq' : z ∈ (N.castSinkPath hv q).vertices) :
    N.swapFirstAt (N.castSinkPath ht p) (N.castSinkPath hv q) hzp' hzq' =
      N.castSinkPath hv (N.swapFirstAt p q hzp hzq) := by
  cases ht
  cases hv
  simp [castSinkPath]

omit [Fintype V] [∀ a b : V, Fintype (a ⟶ b)] in
theorem swapSecondAt_castSinkPaths
    (N : RankedQuiverNetwork R V (Fin n))
    {s t t' u v v' : Fin n} {z : V}
    (ht : t = t') (hv : v = v')
    (p : Quiver.Path (N.source s) (N.sink t))
    (q : Quiver.Path (N.source u) (N.sink v))
    (hzp : z ∈ p.vertices) (hzq : z ∈ q.vertices)
    (hzp' : z ∈ (N.castSinkPath ht p).vertices)
    (hzq' : z ∈ (N.castSinkPath hv q).vertices) :
    N.swapSecondAt (N.castSinkPath ht p) (N.castSinkPath hv q) hzp' hzq' =
      N.castSinkPath ht (N.swapSecondAt p q hzp hzq) := by
  cases ht
  cases hv
  simp [castSinkPath]

/-- The sink-label equality used by the left branch of a family swap. -/
theorem swapLeftSinkEq [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) : family.1 j = (family.1 * Equiv.swap i j) i := by
  simp [Equiv.Perm.mul_apply]

/-- The sink-label equality used by the right branch of a family swap. -/
theorem swapRightSinkEq [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) : family.1 i = (family.1 * Equiv.swap i j) j := by
  simp [Equiv.Perm.mul_apply]

/-- Away from the swapped indices, the sink label is unchanged. -/
theorem swapOtherSinkEq [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) :
    family.1 k = (family.1 * Equiv.swap i j) k := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- Swap two tails in a signed path family at a specified common vertex. -/
@[reducible] def swapSignedFamilyAt [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (_hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    N.toFinitePathNetwork.SignedPathFamily := by
  classical
  refine ⟨family.1 * Equiv.swap i j, ?_⟩
  intro k
  by_cases hki : k = i
  · subst k
    change Quiver.Path (N.source i)
      (N.sink ((family.1 * Equiv.swap i j) i))
    exact N.castSinkPath (N.swapLeftSinkEq family i j)
      (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj)
  · by_cases hkj : k = j
    · subst k
      change Quiver.Path (N.source j)
        (N.sink ((family.1 * Equiv.swap i j) j))
      exact N.castSinkPath (N.swapRightSinkEq family i j)
        (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj)
    · change Quiver.Path (N.source k)
        (N.sink ((family.1 * Equiv.swap i j) k))
      exact N.castSinkPath (N.swapOtherSinkEq family i j k hki hkj)
        (family.2 k)

@[simp] theorem swapSignedFamilyAt_perm [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    (N.swapSignedFamilyAt family i j hij x hxi hxj).1 =
      family.1 * Equiv.swap i j :=
  rfl

theorem swapSignedFamilyAt_path_left [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    (N.swapSignedFamilyAt family i j hij x hxi hxj).2 i =
      N.castSinkPath (N.swapLeftSinkEq family i j)
        (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj) := by
  simp [swapSignedFamilyAt]

theorem swapSignedFamilyAt_path_right [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    (N.swapSignedFamilyAt family i j hij x hxi hxj).2 j =
      N.castSinkPath (N.swapRightSinkEq family i j)
        (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj) := by
  simp [swapSignedFamilyAt, hij.symm]

theorem swapSignedFamilyAt_path_of_ne [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j k : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (N.swapSignedFamilyAt family i j hij x hxi hxj).2 k =
      N.castSinkPath (N.swapOtherSinkEq family i j k hki hkj)
        (family.2 k) := by
  simp [swapSignedFamilyAt, hki, hkj]

@[simp] theorem swapSignedFamilyAt_weight_left [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    N.toFinitePathNetwork.weight
        ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i) =
      Quiver.Path.weight N.edgeWeight
        (N.swapFirstAt (family.2 i) (family.2 j) hxi hxj) := by
  rw [N.swapSignedFamilyAt_path_left]
  simp

@[simp] theorem swapSignedFamilyAt_weight_right [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    N.toFinitePathNetwork.weight
        ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j) =
      Quiver.Path.weight N.edgeWeight
        (N.swapSecondAt (family.2 i) (family.2 j) hxi hxj) := by
  rw [N.swapSignedFamilyAt_path_right]
  simp

theorem swapSignedFamilyAt_weight_of_ne [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j k : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices)
    (hki : k ≠ i) (hkj : k ≠ j) :
    N.toFinitePathNetwork.weight
        ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 k) =
      N.toFinitePathNetwork.weight (family.2 k) := by
  rw [N.swapSignedFamilyAt_path_of_ne
    family i j k hij x hxi hxj hki hkj]
  exact N.weight_castSinkPath
    (N.swapOtherSinkEq family i j k hki hkj) (family.2 k)

theorem mem_swapSignedFamilyAt_left [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    x ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 i).vertices := by
  rw [N.swapSignedFamilyAt_path_left, N.vertices_castSinkPath]
  exact N.mem_swapFirstAt_vertices (family.2 i) (family.2 j) hxi hxj

theorem mem_swapSignedFamilyAt_right [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (i j : Fin n) (hij : i ≠ j) (x : V)
    (hxi : x ∈ (family.2 i).vertices)
    (hxj : x ∈ (family.2 j).vertices) :
    x ∈ ((N.swapSignedFamilyAt family i j hij x hxi hxj).2 j).vertices := by
  rw [N.swapSignedFamilyAt_path_right, N.vertices_castSinkPath]
  exact N.mem_swapSecondAt_vertices (family.2 i) (family.2 j) hxi hxj


end RankedQuiverNetwork

end


end LGV
