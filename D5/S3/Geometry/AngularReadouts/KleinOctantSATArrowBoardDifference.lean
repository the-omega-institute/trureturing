/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardDifference
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowBoardDifference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Factor the difference of two actual board curves with identical lower rows. Each difference of signed top weights is multiplied by the product that omits its column. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardSum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardDifference
open Finset Polynomial
open KleinOctantSATArrowBoardModels (I allow)
open KleinOctantSATArrowBoardSum (matrix top weightedPiece weightedLocal localWeight)
open KleinOctantSATTwoClauseRookCurve (curve)
set_option autoImplicit false
variable {d : ℕ}

def omitted (t : ℚ) (j : I d) := ∏ i ∈ univ.erase j, (1+t+(i.val:ℚ))

private theorem local_sum (t : ℚ) (j i : I d) : (∑ z : Fin 3, localWeight t (some j) i z)=
    let v := Equiv.swap (0 : I d) j i
    if v=j then 1 else 1+t+(v.val:ℚ) := by
  by_cases h : i=0
  · subst i; simp [localWeight,weightedLocal,allow,weightedPiece]
  · by_cases e : i=j
    · subst j; simp [Fin.sum_univ_three,localWeight,weightedLocal,allow,weightedPiece,h,Ne.symm h]
    · simp [Fin.sum_univ_three,localWeight,weightedLocal,allow,weightedPiece,h,e,Ne.symm e,Equiv.swap_apply_of_ne_of_ne h e]

private theorem product (t : ℚ) (j : I d) : (∏ i, ∑ z : Fin 3, localWeight t (some j) i z)=omitted t j := by
  let f (v : I d) := if v=j then 1 else 1+t+(v.val:ℚ)
  simp only [local_sum]
  change (∏ i, f (Equiv.swap 0 j i))=_
  rw [Equiv.prod_comp (Equiv.swap 0 j) f,←mul_prod_erase _ _ (mem_univ j)]
  simp only [f,ite_true,one_mul]
  apply prod_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem difference (a b : I d → ℚ) (t : ℚ) :
    (curve (matrix a)).eval t-(curve (matrix b)).eval t=
      ∑ j,(top a t (some j)-top b t (some j))*omitted t j := by
  simp only [KleinOctantSATArrowBoardSum.grouped,Fintype.sum_option,product,top]
  simp only [sub_mul,sum_sub_distrib]
  ring

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardDifference
