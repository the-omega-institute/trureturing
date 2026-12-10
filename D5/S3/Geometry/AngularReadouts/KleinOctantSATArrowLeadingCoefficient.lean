/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowLeadingCoefficient
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowLeadingCoefficient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Express the entire weighted board curve in the nodal polynomial basis. Its coefficient at the matrix order is one plus the sum of absolute values of the negative entries in the top row. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATWeightedArrowSamples

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowLeadingCoefficient
open Finset Polynomial
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBoardSum (weightedMatrix top)
open KleinOctantSATWeightedArrowSamples (omitted)
open KleinOctantSATTwoClauseRookCurve (curve)
open SignedPermanentInterpolation (entry)
set_option autoImplicit false
variable {d : ℕ}

def node (w : I d → ℚ) (j : I d) := -1-w j
noncomputable def basis (s : Finset (I d)) (w : I d → ℚ) := Lagrange.nodal s (node w)

private theorem evaluation (s : Finset (I d)) (w : I d → ℚ) (x : ℚ) :
    (basis s w).eval x=∏ i ∈ s,(1+x+w i) := by
  rw [basis,Lagrange.eval_nodal]
  apply prod_congr rfl
  intro i _; unfold node; ring

theorem expansion (a w : I d → ℚ) (h0 : w 0=0) (hw : ∀ i,0≤w i) :
    curve (weightedMatrix a w)=basis univ w+∑ j,entry (a j)*basis (univ.erase j) w := by
  apply Polynomial.funext
  intro x
  rw [KleinOctantSATWeightedArrowSamples.evaluate _ _ h0 hw]
  simp only [eval_add,eval_finsetSum,eval_mul,evaluation,top,omitted]

theorem order_coeff (a w : I d → ℚ) (h0 : w 0=0) (hw : ∀ i,0≤w i) :
    (curve (weightedMatrix a w)).coeff (d+1)=1+∑ j,if a j<0 then -(a j) else 0 := by
  classical
  have mon (s : Finset (I d)) : (basis s w).coeff s.card=1 := by
    simpa only [basis,Lagrange.natDegree_nodal] using
      (Lagrange.nodal_monic (s:=s) (v:=node w)).coeff_natDegree
  rw [expansion a w h0 hw,coeff_add,finsetSum_coeff]
  congr 1
  · simpa only [card_univ,Fintype.card_fin] using mon univ
  apply sum_congr rfl
  intro j _
  have deg : (univ.erase j).card=d := by simp
  by_cases h : a j<0
  · simp only [entry,h,ite_true,mul_assoc,coeff_C_mul,coeff_X_mul,←deg,mon,mul_one]
  · have z : (basis (univ.erase j) w).coeff (d+1)=0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [basis,Lagrange.natDegree_nodal,deg]; omega
    simp [entry,h,coeff_C_mul,z]

theorem unique (p q : ℚ[X]) (hp : p.natDegree≤d+1) (hq : q.natDegree≤d+1)
    (hc : p.coeff (d+1)=q.coeff (d+1)) (w : I d → ℚ) (inj : Function.Injective w)
    (hits : ∀ i,p.eval (node w i)=q.eval (node w i)) : p=q := by
  refine Polynomial.eq_of_degree_sub_lt_of_eval_index_eq univ (v:=node w)
    (fun _ _ _ _ eq => inj (by unfold node at eq; linarith)) ?_ (fun i _ => hits i)
  rw [card_univ,Fintype.card_fin,degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub]
  rcases eq_or_lt_of_le hm with e | e
  · simpa [←e] using sub_eq_zero.mpr hc
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt e),coeff_eq_zero_of_natDegree_lt (hq.trans_lt e),sub_zero]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowLeadingCoefficient
