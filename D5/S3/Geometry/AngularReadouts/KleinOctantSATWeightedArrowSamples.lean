/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATWeightedArrowSamples
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATWeightedArrowSamples
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Evaluate an arbitrary nonnegative lower diagonal by omitted-column products. At each negative shifted diagonal, a single top entry survives, and a nonzero rational denominator recovers its signed evaluation. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATArrowBoardSum

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATWeightedArrowSamples
open Finset Polynomial
open KleinOctantSATArrowBoardModels (I allow)
open KleinOctantSATArrowBoardSum (weightedMatrix top weightedLocal weightedPiece)
open KleinOctantSATTwoClauseRookCurve (curve)
set_option autoImplicit false
variable {d : ℕ}

def omitted (w : I d → ℚ) (t : ℚ) (j : I d) := ∏ i ∈ univ.erase j,(1+t+w i)

private theorem row (w : I d → ℚ) (h0 : w 0=0) (t : ℚ) (j i : I d) :
    (∑ z : Fin 3, weightedLocal w t (some j) i z)=
    let v := Equiv.swap (0 : I d) j i
    if v=j then 1 else 1+t+w v := by
  by_cases h : i=0
  · subst i; simp [weightedLocal,allow,weightedPiece]
  · by_cases e : i=j
    · subst j; simp [Fin.sum_univ_three,weightedLocal,allow,weightedPiece,h,Ne.symm h,h0]
    · simp [Fin.sum_univ_three,weightedLocal,allow,weightedPiece,h,e,Ne.symm e,Equiv.swap_apply_of_ne_of_ne h e]

theorem product (w : I d → ℚ) (h0 : w 0=0) (t : ℚ) (j : I d) :
    (∏ i, ∑ z : Fin 3, weightedLocal w t (some j) i z)=omitted w t j := by
  let f (v : I d) := if v=j then 1 else 1+t+w v
  simp only [row w h0]
  change (∏ i, f (Equiv.swap 0 j i))=_
  rw [Equiv.prod_comp (Equiv.swap 0 j) f,←mul_prod_erase _ _ (mem_univ j)]
  simp only [f,ite_true,one_mul]
  apply prod_congr rfl
  intro i hi
  rw [ite_eq_right (mem_erase.mp hi).1]

theorem evaluate (a w : I d → ℚ) (h0 : w 0=0) (hw : ∀ i,0≤w i) (t : ℚ) :
    (curve (weightedMatrix a w)).eval t=
    (∏ i, (1+t+w i))+∑ j,top a t (some j)*omitted w t j := by
  rw [KleinOctantSATArrowBoardSum.grouped_weighted a w hw,Fintype.sum_option]
  simp only [product w h0]
  congr 1
  change 1*_=_
  rw [one_mul]
  apply prod_congr rfl
  intro i _
  by_cases hi : i=0
  · subst i; simp [Fin.sum_univ_three,weightedLocal,allow,weightedPiece,h0]
  · simp [Fin.sum_univ_three,weightedLocal,allow,weightedPiece,hi]

theorem sample (a w : I d → ℚ) (h0 : w 0=0) (hw : ∀ i,0≤w i) (j : I d) :
    (curve (weightedMatrix a w)).eval (-1-w j)=top a (-1-w j) (some j)*omitted w (-1-w j) j := by
  let t := -1-w j
  have van : 1+t+w j=0 := by dsimp [t]; ring
  rw [evaluate a w h0 hw,prod_eq_zero (mem_univ j) van,zero_add,sum_eq_single j]
  · intro i _ hi
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_erase.mpr ⟨Ne.symm hi,mem_univ j⟩) van)
  · simp

theorem recover_top (a w : I d → ℚ) (h0 : w 0=0) (hw : ∀ i,0≤w i) (inj : Function.Injective w)
    (j : I d) : top a (-1-w j) (some j)=(curve (weightedMatrix a w)).eval (-1-w j)/omitted w (-1-w j) j := by
  have nz : omitted w (-1-w j) j≠0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi eq
    apply (mem_erase.mp hi).1
    exact inj (by linarith)
  exact (eq_div_iff nz).mpr (sample a w h0 hw j).symm

/-- At the reconstruction node the signed entry keeps its sign, with a known scale on negative inputs. -/
theorem recover_entry (a w : I d → ℚ) (h0 : w 0=0) (hw : ∀ i,0≤w i) (inj : Function.Injective w)
    (j : I d) : let y := (curve (weightedMatrix a w)).eval (-1-w j)/omitted w (-1-w j) j
    a j=if y<0 then y/(1+w j) else y := by
  dsimp only
  rw [←recover_top a w h0 hw inj j]
  have pos : 0<1+w j := by linarith only [hw j]
  by_cases neg : a j<0
  · have eq : top a (-1-w j) (some j)=a j*(1+w j) := by
      simp [top,SignedPermanentInterpolation.entry,neg]
      ring
    rw [eq,ite_eq_left (mul_neg_of_neg_of_pos neg pos)]
    exact (eq_div_iff pos.ne').mpr rfl
  · simp [top,SignedPermanentInterpolation.entry,neg]

theorem identifiable (a b w : I d → ℚ) (h0 : w 0=0) (hw : ∀ i,0≤w i) (inj : Function.Injective w)
    (same : ∀ j,(curve (weightedMatrix a w)).eval (-1-w j)=(curve (weightedMatrix b w)).eval (-1-w j)) :
    a=b := by
  funext j
  exact (recover_entry a w h0 hw inj j).trans ((same j) ▸ (recover_entry b w h0 hw inj j).symm)

end D5.S3.Geometry.AngularReadouts.KleinOctantSATWeightedArrowSamples
