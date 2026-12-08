/- GID: D5/S3/Geometry/AngularReadouts/FourFramePacking
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FourFramePacking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Thirty-five reusable exponent labels are necessary and sufficient to encode all order-five permutations in four frames if the accepted records may be selected freely. -/
import D5.S3.Geometry.AngularReadouts.FrameMatchingBudget

namespace D5.S3.Geometry.AngularReadouts.FourFramePacking
open SharedSlotPermanentBarrier FrameMatchingBudget SaturatedSlotMultiplicity MvPolynomial
set_option autoImplicit false

/-- The first label assigns two distinct rows to the first two columns.
    Each remaining label assigns a row to one of the last three columns. -/
abbrev Label := {p : Fin 5 × Fin 5 // p.1≠p.2} ⊕ (Fin 3 × Fin 5)

theorem labels : Fintype.card Label=35 := by decide

def encode (π : Equiv.Perm (Fin 5)) : Fin 4 → Label :=
  ![.inl ⟨(π 0,π 1),π.injective.ne (by decide)⟩,.inr (0,π 2),.inr (1,π 3),.inr (2,π 4)]

noncomputable def exponent : Label → Cell 5 →₀ ℕ
  | .inl p => Finsupp.single (p.val.1,0) 1 + Finsupp.single (p.val.2,1) 1
  | .inr p => Finsupp.single (p.2,⟨p.1.val+2,by have := p.1.isLt; omega⟩) 1

theorem represents (π : Equiv.Perm (Fin 5)) : matching π=∑ i, exponent (encode π i) := by
  simp [matching,Fin.sum_univ_succ,encode,exponent,add_assoc]

theorem injective : Function.Injective encode := by
  intro a b eq
  apply matching_injective
  rw [represents a,represents b,eq]

/-- The record set in this statement is specified explicitly. A native
    projection still has to implement its effect via a box and windows. -/
theorem polynomial :
    (∑ r ∈ Finset.univ.image encode, ∏ i, monomial (exponent (r i)) (1 : ℚ))=Statement.perm ℚ 5 := by
  classical
  rw [Finset.sum_image injective.injOn,permanent_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [prod_terms,Finset.prod_const_one,←represents]

theorem optimal {I : Type} [Fintype I] (g : I → Cell 5 →₀ ℕ)
    (all : ∀ π : Equiv.Perm (Fin 5), ∃ f : Fin 4 → I, matching π=∑ i, g (f i)) :
    Fintype.card Label≤Fintype.card I := by
  have h := five_budget g all
  rw [labels]
  change 600+240*1≤24*Fintype.card I at h
  omega

end D5.S3.Geometry.AngularReadouts.FourFramePacking
