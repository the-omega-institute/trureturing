/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFixedCollisionCurves
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFixedCollisionCurves
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Build two signed rational first rows whose full marked-board curve difference is exactly minus the nodal polynomial on every prescribed list of nonnegative rational queries. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCollisionInterpolation
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardDifference

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCollisionCurves
open Finset Polynomial
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBoardSum (matrix top)
open KleinOctantSATArrowBoardDifference (omitted difference)
open KleinOctantSATFixedCollisionInterpolation (factor coeff residual target expansion last_nonnegative)
open KleinOctantSATTwoClauseRookCurve (curve)
open SignedPermanentInterpolation (entry node)
set_option autoImplicit false
variable {d : ℕ}

noncomputable def positiveRow (t : I d → ℚ) (j : I d) : ℚ := max (coeff t j) 0
noncomputable def negativeRow (t : I d → ℚ) (j : I d) : ℚ := if j=Fin.last d then -1 else max (-(coeff t j)) 0

private theorem weight (t : I d → ℚ) (ht : ∀ i,0≤t i) (x : ℚ) (j : I d) :
    top (positiveRow t) x (some j)-top (negativeRow t) x (some j)=
      coeff t j-(if j=Fin.last d then x else 0) := by
  by_cases e : j=Fin.last d
  · subst j
    have h := last_nonnegative t ht
    simp [top,positiveRow,negativeRow,entry,max_eq_left h,not_lt.mpr h]
  · have nn : 0≤max (-(coeff t j)) 0 := le_max_right _ _
    have pos : 0≤max (coeff t j) 0 := le_max_right _ _
    simp [top,positiveRow,negativeRow,entry,e,not_lt.mpr nn,not_lt.mpr pos]

private theorem weights_sum (t : I d → ℚ) (ht : ∀ i,0≤t i) (x : ℚ) :
    (curve (matrix (positiveRow t))).eval x-(curve (matrix (negativeRow t))).eval x=
      (∑ j, coeff t j*omitted x j)-x*omitted x (Fin.last d) := by
  rw [difference]
  simp only [weight t ht,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

private theorem basis_eval (x : ℚ) (j : I d) :
    (factor j).eval (-(1+x))=(-1:ℚ)^d*omitted x j := by
  rw [KleinOctantSATFixedCollisionInterpolation.factor,Lagrange.eval_nodal]
  have h (i : I d) : -(1+x)-node i= -(1+x+(i.val:ℚ)) := by unfold node; ring
  simp only [h,prod_neg,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,Nat.add_sub_cancel,omitted]

private theorem target_eval (x : ℚ) (t : I d → ℚ) :
    (target t).eval (-(1+x))=(-1:ℚ)^(d+1)*∏ i,(x-t i) := by
  rw [target,Lagrange.eval_nodal]
  have h (i : I d) : -(1+x)- -(1+t i)= -(x-t i) := by ring
  simp only [h,prod_neg,card_univ,Fintype.card_fin]

theorem curve_difference (t : I d → ℚ) (ht : ∀ i,0≤t i) (x : ℚ) :
    (curve (matrix (positiveRow t))).eval x-(curve (matrix (negativeRow t))).eval x= -(∏ i,(x-t i)) := by
  rw [weights_sum t ht]
  have h := congrArg (Polynomial.eval (-(1+x))) (expansion t)
  simp only [KleinOctantSATFixedCollisionInterpolation.residual,eval_sub,eval_mul,eval_add,eval_X,eval_one,target_eval,basis_eval,eval_finsetSum,eval_C,pow_succ] at h
  have normalize (j : I d) : coeff t j*((-1:ℚ)^d*omitted x j)=(-1:ℚ)^d*(coeff t j*omitted x j) := by ring
  simp only [normalize,←mul_sum] at h
  apply mul_left_cancel₀ (pow_ne_zero d (show (-1:ℚ)≠0 by norm_num))
  linarith only [h]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFixedCollisionCurves
