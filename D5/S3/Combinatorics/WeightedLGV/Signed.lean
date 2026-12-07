/- GID: D5/S3/Combinatorics/WeightedLGV/Signed
   generality: G
   mirror-B: D5/B/S3/Combinatorics/WeightedLGV/Signed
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


import D5.S3.Combinatorics.WeightedLGV.Collision
import D5.S3.Combinatorics.WeightedLGV.Determinant

set_option Elab.async false

/-!
# Weighted Lindström--Gessel--Viennot cancellation for ranked quivers
-/



namespace LGV

open Quiver
open scoped BigOperators

noncomputable section

universe u v

namespace RankedQuiverNetwork

variable {R : Type u} {V : Type v} {n : ℕ}
variable [Quiver V] [Fintype V] [DecidableEq V]
variable [∀ a b : V, Fintype (a ⟶ b)]

/-- The canonical involution on intersecting signed path families. -/
def firstCollisionSwap [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n)) :
    {family : N.toFinitePathNetwork.SignedPathFamily //
      ¬N.SignedVertexDisjoint family} →
    {family : N.toFinitePathNetwork.SignedPathFamily //
      ¬N.SignedVertexDisjoint family} :=
  fun b => ⟨N.swapAtFirstCollision b.1 b.2,
    N.swapAtFirstCollision_not_signedVertexDisjoint b.1 b.2⟩

theorem signedFamilyWeight_swapAtFirstCollision [CommRing R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (hbad : ¬N.SignedVertexDisjoint family) :
    N.toFinitePathNetwork.signedFamilyWeight
        (N.swapAtFirstCollision family hbad) =
      -N.toFinitePathNetwork.signedFamilyWeight family := by
  let i := N.firstCollisionLeft family hbad
  let j := N.firstCollisionRight family hbad
  let x := N.firstCollisionVertex family hbad
  have hij : i ≠ j := (N.firstCollisionLeft_lt_right family hbad).ne
  have hxi : x ∈ (family.2 i).vertices :=
    N.firstCollisionVertex_mem_left family hbad
  have hxj : x ∈ (family.2 j).vertices :=
    N.firstCollisionVertex_mem_right family hbad
  simpa [swapAtFirstCollision, i, j, x] using
    (N.signedFamilyWeight_swapSignedFamilyAt family i j hij x hxi hxj)

theorem swapAtFirstCollision_twice [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (hbad : ¬N.SignedVertexDisjoint family) :
    N.swapAtFirstCollision
        (N.swapAtFirstCollision family hbad)
        (N.swapAtFirstCollision_not_signedVertexDisjoint family hbad) =
      family := by
  let i := N.firstCollisionLeft family hbad
  let j := N.firstCollisionRight family hbad
  let x := N.firstCollisionVertex family hbad
  have hij : i ≠ j := (N.firstCollisionLeft_lt_right family hbad).ne
  have hxi : x ∈ (family.2 i).vertices :=
    N.firstCollisionVertex_mem_left family hbad
  have hxj : x ∈ (family.2 j).vertices :=
    N.firstCollisionVertex_mem_right family hbad
  have hbad' : ¬N.SignedVertexDisjoint
      (N.swapSignedFamilyAt family i j hij x hxi hxj) :=
    N.not_signedVertexDisjoint_swapSignedFamilyAt family i j hij x hxi hxj
  have hi' : N.firstCollisionLeft
      (N.swapSignedFamilyAt family i j hij x hxi hxj) hbad' = i := by
    simpa [swapAtFirstCollision, i, j, x] using
      N.firstCollisionLeft_swapAtFirstCollision family hbad
  have hj' : N.firstCollisionRight
      (N.swapSignedFamilyAt family i j hij x hxi hxj) hbad' = j := by
    simpa [swapAtFirstCollision, i, j, x] using
      N.firstCollisionRight_swapAtFirstCollision family hbad
  have hx' : N.firstCollisionVertex
      (N.swapSignedFamilyAt family i j hij x hxi hxj) hbad' = x := by
    simpa [swapAtFirstCollision, i, j, x] using
      N.firstCollisionVertex_swapAtFirstCollision family hbad
  simpa [swapAtFirstCollision, i, j, x, hi', hj', hx'] using
    N.swapSignedFamilyAt_twice family i j hij x hxi hxj

theorem swapAtFirstCollision_ne [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (family : N.toFinitePathNetwork.SignedPathFamily)
    (hbad : ¬N.SignedVertexDisjoint family) :
    N.swapAtFirstCollision family hbad ≠ family := by
  let i := N.firstCollisionLeft family hbad
  let j := N.firstCollisionRight family hbad
  have hij : i ≠ j := (N.firstCollisionLeft_lt_right family hbad).ne
  intro heq
  have hperm := congrArg (fun f => f.1 i) heq
  have hji : j = i := family.1.injective (by
    simpa [swapAtFirstCollision, i, j, swapSignedFamilyAt,
      Equiv.Perm.mul_apply] using hperm)
  exact hij hji.symm

theorem firstCollisionSwap_involutive [Monoid R]
    (N : RankedQuiverNetwork R V (Fin n))
    (b : {family : N.toFinitePathNetwork.SignedPathFamily //
      ¬N.SignedVertexDisjoint family}) :
    N.firstCollisionSwap (N.firstCollisionSwap b) = b := by
  apply Subtype.ext
  dsimp only [firstCollisionSwap]
  exact N.swapAtFirstCollision_twice b.1 b.2

theorem det_pathMatrix_eq_sum_signedVertexDisjoint [CommRing R]
    (N : RankedQuiverNetwork R V (Fin n)) :
    Matrix.det N.pathMatrix =
      ∑ family : {family : N.toFinitePathNetwork.SignedPathFamily //
        N.SignedVertexDisjoint family},
        N.toFinitePathNetwork.signedFamilyWeight family.1 := by
  have hcancel : ∀ b : {family : N.toFinitePathNetwork.SignedPathFamily //
      ¬N.SignedVertexDisjoint family},
      N.toFinitePathNetwork.signedFamilyWeight b.1 +
        N.toFinitePathNetwork.signedFamilyWeight (N.firstCollisionSwap b).1 = 0 :=
    fun b => N.toFinitePathNetwork.signedFamilyWeight_add_eq_zero_of_swap_eq_neg
      (N.signedFamilyWeight_swapAtFirstCollision b.1 b.2)
  have hfixed : ∀ b : {family : N.toFinitePathNetwork.SignedPathFamily //
      ¬N.SignedVertexDisjoint family},
      N.toFinitePathNetwork.signedFamilyWeight b.1 ≠ 0 →
        N.firstCollisionSwap b ≠ b := fun b _ hb =>
    N.swapAtFirstCollision_ne b.1 b.2 (congrArg Subtype.val hb)
  exact FinitePathNetwork.det_matrix_eq_sum_goodFamilies_of_bad_involution
    N.toFinitePathNetwork N.SignedVertexDisjoint N.firstCollisionSwap
    hcancel hfixed N.firstCollisionSwap_involutive

end RankedQuiverNetwork

end

end LGV
