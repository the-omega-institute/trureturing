/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATArrowInverse
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATArrowInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Give an explicit rational inverse for target board polynomials wherever the reconstructed parameters have the required signs and the shifted diagonal nodes are distinct. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowLeadingCoefficient

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowInverse
open Finset Polynomial
open KleinOctantSATArrowBoardModels (I)
open KleinOctantSATArrowBoardSum (weightedMatrix top)
open KleinOctantSATArrowLeadingCoefficient (node order_coeff)
open KleinOctantSATWeightedArrowSamples (omitted sample)
open KleinOctantSATTwoClauseRookCurve (curve)
open SignedPermanentInterpolation (entry)
set_option autoImplicit false
variable {d : ℕ}

def diagonal (s : I d) (c : ℚ) (i : I d) : ℚ := if i=s then (i.val:ℚ)*c else i.val
def scale (d : ℕ) : ℚ := ∏ i ∈ (univ : Finset (I d)).erase 0,(i.val:ℚ)
theorem scale_pos : 0<scale d := by
  unfold scale
  apply Finset.prod_pos
  intro (i : I d) hi
  have ne : i≠0 := (mem_erase.mp hi).1
  exact_mod_cast (Nat.pos_of_ne_zero (fun h => ne (Fin.ext h)) : 0 < i.val)

theorem zero_weight (s : I d) (c : ℚ) : diagonal s c 0=0 := by simp [diagonal]
theorem scale_at (s : I d) (hs : s≠0) (c : ℚ) :
    omitted (diagonal s c) (-1) 0=c*scale d := by
  have mem : s∈(univ : Finset (I d)).erase 0 := mem_erase.mpr ⟨hs,mem_univ _⟩
  unfold omitted scale
  simp only [add_neg_cancel,zero_add]
  rw [←mul_prod_erase _ _ mem,←mul_prod_erase _ (fun i : I d => (i.val:ℚ)) mem]
  simp only [diagonal,ite_true]
  have rest : (∏ i ∈ (univ.erase (0:I d)).erase s,if i=s then (i.val:ℚ)*c else i.val)=
      ∏ i ∈ (univ.erase (0:I d)).erase s,(i.val:ℚ) := by
    apply prod_congr rfl; intro i hi; rw [ite_eq_right (mem_erase.mp hi).1]
  rw [rest]; ring

noncomputable def leading (q : ℚ[X]) (d : ℕ) := q.coeff (d+1)-1
noncomputable def adjust (q : ℚ[X]) (d : ℕ) := -q.eval (-1)/(leading q d*scale d)
noncomputable def ratio (q : ℚ[X]) (w : I d → ℚ) (i : I d) := q.eval (node w i)/omitted w (node w i) i
noncomputable def firstRow (q : ℚ[X]) (w : I d → ℚ) (i : I d) := if i=0 then -leading q d else ratio q w i

theorem denominator (w : I d → ℚ) (inj : Function.Injective w) (j : I d) :
    omitted w (node w j) j≠0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi e
  apply (mem_erase.mp hi).1
  apply inj; unfold node at e; linarith

theorem inverse (q : ℚ[X]) (s : I d) (hs : s≠0) (degree : q.natDegree≤d+1)
    (hb : 0<leading q d) (hw : ∀ i,0≤diagonal s (adjust q d) i)
    (inj : Function.Injective (diagonal s (adjust q d)))
    (positive : ∀ i,i≠0 → 0≤ratio q (diagonal s (adjust q d)) i) :
    let w := diagonal s (adjust q d)
    curve (weightedMatrix (firstRow q w) w)=q := by
  let w := diagonal s (adjust q d)
  let a := firstRow q w
  have h0 : w 0=0 := zero_weight ..
  change curve (weightedMatrix (firstRow q w) w)=q
  refine KleinOctantSATArrowLeadingCoefficient.unique _ q (KleinOctantSATTwoClauseRookCurve.degree _) degree ?_ w inj ?_
  · rw [order_coeff _ _ h0 hw,sum_eq_single (0:I d)]
    · change (1+if -leading q d<0 then -(-leading q d) else 0)=_
      rw [ite_eq_left (neg_lt_zero.mpr hb),neg_neg]; unfold leading; ring
    · intro i _ ne
      change (if firstRow q w i<0 then -firstRow q w i else 0)=0
      rw [firstRow,ite_eq_right ne,ite_eq_right (not_lt.mpr (positive i ne))]
    · simp
  intro i
  rw [show node w i= -1-w i by rfl,sample _ _ h0 hw]
  by_cases hi : i=0
  · subst i
    rw [h0,sub_zero,scale_at s hs]
    simp only [top,firstRow,ite_true,entry,neg_lt_zero.mpr hb,neg_neg,eval_mul,eval_C,eval_X]
    unfold adjust
    field_simp [hb.ne',(scale_pos (d:=d)).ne']
  · have v : ¬ratio q w i<0 := not_lt.mpr (positive i hi)
    simp only [top,firstRow,ite_eq_right hi,entry,ite_eq_right v,eval_C]
    exact div_mul_cancel₀ _ (denominator w inj i)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowInverse
