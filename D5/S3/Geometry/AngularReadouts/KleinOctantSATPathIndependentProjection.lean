/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPathIndependentProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPathIndependentProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The multivariate independence polynomial of an arbitrary finite edge list is a direct substitution into the vertex-weighted partition function of one paired face network. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentEncoding
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPinnedPathWeights

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentProjection
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
open KleinOctantSATPathIndependentEncoding
set_option autoImplicit false
variable {V E R : Type} [CommSemiring R]

def activity (w : V → R) : V ⊕ V → Axis → R
  | .inl v,x => if x=0 then 0 else if x=1 then w v else 1
  | .inr _,x => if x=1 then 0 else 1

variable [Fintype V] [Fintype E] (d : E → V × V) (w : V → R)

private theorem active_weight (a : V → Bool) :
    (∏ i,activity w i (paint a i)) = ∏ v,if a v then w v else 1 := by
  rw [Fintype.prod_sum_type]
  have l (v : V) : activity w (.inl v) (paint a (.inl v))=(if a v then w v else 1) := by
    cases h : a v <;> simp [activity,paint,leftAxis,h]
  have r (v : V) : activity w (.inr v) (paint a (.inr v))=1 := by
    cases h : a v <;> simp [activity,paint,rightAxis,h]
  simp only [l,r,prod_const_one,mul_one]

private theorem outside (p : V ⊕ V → Axis) (h : ¬∃ a,paint a=p) :
    (multiplicity (ends d) orient p : R)*(∏ i,activity w i (p i))=0 := by
  classical
  have fail : ∃ v,¬Fits (p (.inl v)) (p (.inr v)) := by
    by_contra! all
    apply h
    refine ⟨read p,?_⟩
    funext i
    rcases i with v|v
    · rcases all v with ⟨hl,_⟩|⟨hl,_⟩ <;> simp [paint,KleinOctantSATPathIndependentEncoding.read,leftAxis,hl]
    · rcases all v with ⟨hl,hr⟩|⟨hl,hr⟩ <;> simp [paint,KleinOctantSATPathIndependentEncoding.read,rightAxis,hl,hr]
  obtain ⟨v,hv⟩ := fail
  by_cases hl : p (.inl v)=0
  · rw [prod_eq_zero (i:=Sum.inl v) (mem_univ _) (by simp [activity,hl]),mul_zero]
  by_cases hr : p (.inr v)=1
  · rw [prod_eq_zero (i:=Sum.inr v) (mem_univ _) (by simp [activity,hr]),mul_zero]
  rw [factors,prod_eq_zero (i:=v) (mem_univ _) (mismatch _ _ hl hr hv)]
  simp

open scoped Classical in
noncomputable def partition :=
  ∑ z : Model (ends d) orient, ∏ i,KleinOctantSATPinnedPathWeights.unary (activity w) i (z.val i)

open scoped Classical in
theorem project :
    partition d w = ∑ a : {a : V → Bool // Independent d a}, ∏ v,if a.val v then w v else 1 := by
  rw [partition,KleinOctantSATPinnedPathWeights.partition]
  let good := univ.filter (Independent d)
  let mass := fun p : V ⊕ V → Axis => (multiplicity (ends d) orient p : R)*(∏ i,activity w i (p i))
  have supported (p : V ⊕ V → Axis) (_ : p∈univ) (out : p∉good.image paint) : mass p=0 := by
    by_cases form : ∃ a,paint a=p
    · obtain ⟨a,rfl⟩ := form
      have bad : ¬Independent d a := fun ha => out (mem_image.mpr ⟨a,by simp [good,ha],rfl⟩)
      simp [mass,paint_count,bad]
    · exact outside d w p form
  rw [Subsingleton.elim (fun x y : V ⊕ V => Classical.propDecidable (x=y)) (inferInstance : DecidableEq (V ⊕ V))]
  change ∑ p,mass p=_
  rw [←sum_subset (subset_univ (good.image paint)) supported,sum_image (Function.LeftInverse.injective inverse).injOn]
  rw [←sum_subtype good (F:=inferInstance) (p:=Independent d) (fun a => by simp [good]) (fun a => ∏ v,if a v then w v else 1)]
  apply sum_congr rfl
  intro a ha
  have ok := (mem_filter.mp ha).2
  simp only [mass,paint_count,ite_eq_left ok,Nat.cast_one,one_mul,active_weight]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPathIndependentProjection
