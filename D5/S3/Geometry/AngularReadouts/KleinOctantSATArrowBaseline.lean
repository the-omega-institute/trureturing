/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowBaseline
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowBaseline
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Certify a single rational base board at each order. The inverse scale, signed first coefficient and every reconstructed positive top weight are exactly one there. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowInverse

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBaseline
open Finset Polynomial
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBoardSum (weightedMatrix top)
open KleinOctantSATArrowLeadingCoefficient (node order_coeff)
open KleinOctantSATArrowInverse (diagonal leading adjust ratio scale scale_pos scale_at)
open KleinOctantSATWeightedArrowSamples (omitted sample recover_top)
open KleinOctantSATTwoClauseRookCurve (curve)
open SignedPermanentInterpolation (entry)
set_option autoImplicit false
variable {d : ℕ}

def weights (i : I d) : ℚ := i.val
def row (i : I d) : ℚ := if i=0 then -1 else 1
def board (d : ℕ) := weightedMatrix (@row d) weights
noncomputable abbrev base (d : ℕ) := curve (board d)
theorem weights_injective : Function.Injective (@weights d) := fun _ _ e => Fin.ext (Nat.cast_injective e)
theorem weights_nonneg (i : I d) : 0≤weights i := Nat.cast_nonneg _
theorem diag_one (s : I d) : diagonal s 1=weights := by funext i; simp [diagonal,weights]
theorem leading_one : leading (base d) d=1 := by
  rw [leading,base,board,order_coeff _ _ (by rfl) weights_nonneg,sum_eq_single (0:I d)]
  · norm_num [row]
  · intro i _ ne; simp [row,ne]
  · simp

theorem at_signed (s : I d) (hs : s≠0) : (base d).eval (-1)= -scale d := by
  have e := sample (@row d) weights (by rfl) weights_nonneg (0:I d)
  have om := scale_at s hs 1
  rw [diag_one,one_mul] at om
  simpa [top,row,weights,entry,om,base,board] using e

theorem adjust_one (s : I d) (hs : s≠0) : adjust (base d) d=1 := by
  rw [adjust,at_signed s hs,leading_one,one_mul,neg_neg,div_self (scale_pos (d:=d)).ne']

theorem ratio_one {i : I d} (hi : i≠0) : ratio (base d) weights i=1 := by
  have e := recover_top (@row d) weights (by rfl) weights_nonneg weights_injective i
  change (curve (weightedMatrix row weights)).eval (node weights i)/omitted weights (node weights i) i=1
  simpa [node,top,row,hi,entry,show ¬(1:ℚ)<0 by decide] using e.symm

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBaseline
