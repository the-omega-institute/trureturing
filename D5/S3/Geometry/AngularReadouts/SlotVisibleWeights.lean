/- GID: D5/S3/Geometry/AngularReadouts/SlotVisibleWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotVisibleWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Slot-only weights factor through a fixed visible history. A product of visible constants or matrix entries cannot project its completion sum to the permanent in order at least two. -/
import D5.S3.Geometry.AngularReadouts.SlotCompletion
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.Perm

namespace D5.S3.Geometry.AngularReadouts.SlotVisibleWeights
open IntervalSlotReader IntervalTape SlotCompletion
set_option autoImplicit false

theorem collapse {R : Type*} [AddCommMonoid R] (ss : List Slot) (ws : List Window)
    (weight : List Slot → R) :
    ∑ gs ∈ completions ss ws, weight (gs.map slot) = (completions ss ws).card • weight ss := by
  classical
  calc
    _ = ∑ _gs ∈ completions ss ws, weight ss := Finset.sum_congr rfl fun gs hg =>
      congrArg weight ((mem_completions _ _ _).mp hg).1
    _ = _ := Finset.sum_const _

abbrev Label (k : ℕ) := ℚ ⊕ (Fin k × Fin k)
abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℚ

def productAt {k : ℕ} (xs : List (Label k)) (A : Mat k) :=
  (xs.map (Sum.elim id fun (i,j) => A i j)).prod

private def ones (k : ℕ) : Mat k := Matrix.of fun _ _ => 1

private theorem evaluate_identity {k : ℕ} (xs : List (Label k)) :
    productAt xs 1=0 ∨ productAt xs 1=productAt xs (ones k) := by
  induction xs with
  | nil => simp [productAt]
  | cons x xs ih =>
    rcases ih with h|h
    · cases x <;> simp_all [productAt]
    · cases x with
      | inl a => simp_all [productAt]
      | inr p =>
        by_cases eq : p.1=p.2 <;> simp_all [productAt,ones,Matrix.one_apply]

theorem no_permanent {k : ℕ} (hk : 2≤k) (ss : List Slot) (ws : List Window)
    (labels : List Slot → List (Label k)) :
    ¬ ∀ A : Mat k, (∑ gs ∈ completions ss ws, productAt (labels (gs.map slot)) A)=A.permanent := by
  intro eq
  have atId := eq 1
  have atAll := eq (ones k)
  rw [collapse _ _ (fun s => productAt (labels s) (1 : Mat k)),Matrix.permanent_one] at atId
  rw [collapse _ _ (fun s => productAt (labels s) (ones k))] at atAll
  have full : (ones k).permanent=(k.factorial : ℚ) := by simp [ones,Matrix.permanent,Fintype.card_perm]
  have gt : (1:ℚ)<(k.factorial:ℚ) := by exact_mod_cast (Nat.one_lt_factorial.mpr hk)
  rcases evaluate_identity (labels ss) with h|h
  · simp [h] at atId
  · rw [h,atAll,full] at atId
    linarith

end D5.S3.Geometry.AngularReadouts.SlotVisibleWeights
