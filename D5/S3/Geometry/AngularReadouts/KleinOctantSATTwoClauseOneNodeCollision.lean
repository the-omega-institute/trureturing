/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseOneNodeCollision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTwoClauseOneNodeCollision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exhibit signed rational diagonal matrices with identical full weight tables at any prescribed nonnegative scalar node and distinct permanents. This blocks every decoder of just that one observation. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseFixedNodes

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseOneNodeCollision
open Finset Polynomial ThreeLiteralRookClauses
open KleinOctantSATTwoClauseNonnegativeQueries (weights)
open KleinOctantSATTwoClauseRookCurve (leaf)
open KleinOctantSATTwoClauseFixedNodes (fileValue)
open SignedPermanentInterpolation (entry)
set_option autoImplicit false

/-- Change the first element of the identity diagonal to x. -/
def board (k : ℕ) (x : ℚ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  Matrix.diagonal (fun i => if i=0 then x else 1)

theorem permanent (k : ℕ) (x : ℚ) : (board k x).permanent=x := by
  simp [board,Matrix.permanent_diagonal]

theorem same_weights (k : ℕ) (t : ℚ) (ht : 0≤t) : weights (board k t) t=weights (board k (-1)) t := by
  have each (i j : Fin (k+1)) : (entry (board k t i j)).eval t=(entry (board k (-1) i j)).eval t := by
    by_cases hij : i=j
    · subst j
      by_cases hi : i=0
      · simp [board,hi,entry,not_lt.mpr ht]
      · simp [board,hi]
    · simp [board,Matrix.diagonal_apply_ne _ hij]
  have same (s : Fin (Area (k+1)+(k+1))) : (leaf (board k t) s).eval t=(leaf (board k (-1)) s).eval t := by
    obtain ⟨u,rfl⟩ := finSumFinEquiv.surjective s
    cases u with
    | inr i => simp [leaf]
    | inl c =>
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective c
      simpa only [leaf,Equiv.symm_apply_apply,Sum.elim_inl,ThreeLiteralReverseProjection.unflatten] using each i j
  funext i b
  simp only [weights,same]

theorem no_decoder (k : ℕ) (t : ℚ) (ht : 0≤t) :
    ¬∃ read : ℚ → ℚ, ∀ A : Matrix (Fin (k+1)) (Fin (k+1)) ℚ, read (fileValue A t)=A.permanent := by
  rintro ⟨read,h⟩
  have equal : fileValue (board k t) t=fileValue (board k (-1)) t := by
    unfold fileValue
    rw [same_weights k t ht]
  have a := h (board k t)
  have b := h (board k (-1))
  rw [equal,permanent] at a
  rw [permanent] at b
  linarith

end D5.S3.Geometry.AngularReadouts.KleinOctantSATTwoClauseOneNodeCollision
