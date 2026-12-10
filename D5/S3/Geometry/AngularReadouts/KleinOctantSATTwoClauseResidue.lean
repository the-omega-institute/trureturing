/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseResidue
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseResidue
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Represent the integer permanent by a nonnegative evaluation of the same marked board modulo an odd integer. Decode a signed answer in a known interval. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseNonnegativeQueries

import Mathlib.Algebra.BigOperators.ModEq

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidue
open Finset ThreeLiteralRookClauses
open KleinOctantSATTwoClauseRookCurve (BoardModel)
open ThreeLiteralReverseProjection (substitution)
set_option autoImplicit false
variable {k : ℕ}

def partition (w : Fin (Area k+k) → ℤ) : ℤ :=
  ∑ a : BoardModel k, ∏ s, if a.val s then w s else 1

/-- Each selected grid square contributes its matrix entry; the empty-row marker has weight -1. -/
def signed (A : Matrix (Fin k) (Fin k) ℤ) := substitution A
def rational (A : Matrix (Fin k) (Fin k) ℤ) := A.map (Int.cast : ℤ → ℚ)

theorem partition_cast (w : Fin (Area k+k) → ℤ) :
    (partition w : ℚ)=∑ a : BoardModel k, ∏ s, if a.val s then (w s : ℚ) else 1 := by
  simp only [partition,Int.cast_sum,Int.cast_prod]
  apply sum_congr rfl
  intro a _
  apply prod_congr rfl
  intro s _
  cases a.val s <;> simp

theorem partition_signed (A : Matrix (Fin k) (Fin k) ℤ) : partition (signed A)=A.permanent := by
  have h := DiagonalSlotRooks.independent_permanent (rational A)
  have atLeaf (s : Fin (Area k+k)) : ((signed A s : ℤ) : ℚ)=substitution (rational A) s := by
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
    cases u <;> simp [signed,substitution,ThreeLiteralReverseProjection.unflatten,rational]
  have cast : ((partition (signed A) : ℤ) : ℚ)=(A.permanent : ℚ) := by
    rw [partition_cast]
    simp only [atLeaf]
    rw [h]
    simp [Matrix.permanent,rational]
  exact_mod_cast cast

def residue (m : ℤ) (w : Fin (Area k+k) → ℤ) := fun s => w s % m

theorem congruent (m : ℤ) (w : Fin (Area k+k) → ℤ) : Int.ModEq m (partition (residue m w)) (partition w) := by
  apply Int.ModEq.sum
  intro a _
  apply Int.ModEq.prod
  intro s _
  cases a.val s <;> simp [residue,Int.ModEq]

/-- Shift the symmetric interval into [0,2H], take its residue, then shift back. -/
def center (H : ℕ) (y : ℤ) : ℤ := (y+H)%(2*(H : ℤ)+1)-H

theorem center_eq (H : ℕ) {x y : ℤ} (eq : Int.ModEq (2*(H : ℤ)+1) y x)
    (lo : -(H : ℤ)≤x) (hi : x≤(H : ℤ)) : center H y=x := by
  have h := eq.add (Int.ModEq.refl (H : ℤ))
  change (y+H)%(2*(H : ℤ)+1)=(x+H)%(2*(H : ℤ)+1) at h
  rw [center,h,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem recover (A : Matrix (Fin k) (Fin k) ℤ) (H : ℕ)
    (lo : -(H : ℤ)≤A.permanent) (hi : A.permanent≤(H : ℤ)) :
    center H (partition (residue (2*(H : ℤ)+1) (signed A)))=A.permanent := by
  apply center_eq H _ lo hi
  rw [←partition_signed]
  exact congruent _ _

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseResidue
