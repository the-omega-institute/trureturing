/- GID: D5/S3/Geometry/AngularReadouts/BicliqueReferenceWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BicliqueReferenceWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Nine forbidden anchor entries select the identity frame in weighted sums. Every anchor-only zero-one filter rejecting all nine reflected frames needs at least nine forbidden entries. -/
import D5.S3.Geometry.AngularReadouts.BicliqueReferenceWindows
import D5.S3.Geometry.AngularReadouts.StarResiduePolynomial

namespace D5.S3.Geometry.AngularReadouts.BicliqueReferenceWeights
open NineResidueReference BicliqueReferenceWindows BicliqueSupportWindows UnitBicliqueWindows MvPolynomial
set_option autoImplicit false
variable {m n : ℕ} {R : Type} [CommSemiring R]

def enabled (k x : Z) : Bool := decide ((k≠0 ∨ x=0) ∧ (k≠1 ∨ x≠8))

theorem selects : ∀ f : Frame, (∀ k, enabled k (act f k)=true) ↔ f=(0,true) := by decide

def forbidden (allow : Z → Z → Bool) : Finset (Z × Z) := Finset.univ.filter (fun p => !(allow p.1 p.2))

theorem nine_zeros : (forbidden enabled).card=9 := by decide

theorem optimal (allow : Z → Z → Bool) (reject : ∀ t : Z, ∃ i, allow i (act (t,false) i)=false) :
    9 ≤ (forbidden allow).card := by
  classical
  have cover : (Finset.univ : Finset Z) ⊆ (forbidden allow).image (fun p => p.2+p.1) := by
    intro t _
    obtain ⟨i,h⟩ := reject t
    exact Finset.mem_image.mpr ⟨(i,act (t,false) i),by simp [forbidden,h],by simp [act]⟩
  exact (Finset.card_le_card cover).trans Finset.card_image_le

def assignment (w : Vertex n m → Z → R) : Vertex (n+9) (m+9) × Z → R
  | (.inl i,x) => Sum.elim (fun a => w (.inl a) x) (fun k => if enabled k x then 1 else 0) (finSumFinEquiv.symm i)
  | (.inr j,x) => Sum.elim (fun b => w (.inr b) x) (fun _ => 1) (finSumFinEquiv.symm j)

private theorem mass (w : Vertex n m → Z → R) (f : Frame) (c : Vertex n m → Z) :
    (∏ i, assignment w (i,lift f c i)) = if f=(0,true) then ∏ i, w i (c i) else 0 := by
  have pins : (∏ k : Z, if enabled k (act f k) then (1:R) else 0) =
      if f=(0,true) then 1 else 0 := by
    by_cases e : f=(0,true)
    · simp [e,show ∀ k : Z, enabled k (act (0,true) k)=true by decide]
    · obtain ⟨k,h⟩ := not_forall.mp (fun h => e ((selects f).mp h))
      rw [ite_eq_right e]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right h)
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  rw [← finSumFinEquiv.prod_comp (fun i => assignment w (.inl i,lift f c (.inl i))),
    ← finSumFinEquiv.prod_comp (fun j => assignment w (.inr j,lift f c (.inr j)))]
  simp only [Fintype.prod_sum_type,assignment,lift,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr,id_eq,
    Finset.prod_const_one,mul_one]
  change ((∏ i, w (.inl i) (act f (c (.inl i)))) * (∏ k : Z, if enabled k (act f k) then (1:R) else 0)) *
    (∏ j, w (.inr j) (act f (c (.inr j)))) = _
  rw [pins]
  split <;> simp_all [act]

open scoped Classical in
theorem evaluate [Algebra ℚ R] (g : Labels n m) (p : Vertex n m → Palette) (w : Vertex n m → Z → R) :
    aeval (assignment w) (StarResiduePolynomial.polynomial (windows (augmented g p))) =
      ∑ c : Listed g p, ∏ i, w i (c.val.val i) := by
  simp only [StarResiduePolynomial.polynomial,map_sum,map_prod,aeval_X]
  rw [← (equivalence g p).sum_comp,Fintype.sum_prod_type]
  change (∑ f, ∑ c : Listed g p, ∏ i, assignment w (i,lift f c.val.val i))=_
  simp only [mass,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

end D5.S3.Geometry.AngularReadouts.BicliqueReferenceWeights
