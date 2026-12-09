/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPadding
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPadding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The physical certificates over an assignment to occurring variables form a Boolean cube on the unused input slots. Its cardinality and the corresponding separable weight factors are exact. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantCompiledCertificates

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPadding
set_option autoImplicit false

open KleinOctantCompiledCertificates KleinOctantMixedClausePairs KleinOctantLiteralListReduction
open KleinOctantBinaryCNF
variable {c n : ℕ}

def occurs (f : Matrix c n) (j : Fin n) := ∃ r p, f r j p=true
instance (f : Matrix c n) (j : Fin n) : Decidable (occurs f j) := by unfold occurs; infer_instance
abbrev Used (f : Matrix c n) := {j // occurs f j}
abbrev Unused (f : Matrix c n) := {j // ¬occurs f j}
abbrev Supported (f : Matrix c n) := {x : Used f → Bool // ∀ r, ∃ j, f r j.val (x j)=true}

/-- Restriction and arbitrary filling of unmentioned slots are inverse operations. -/
def splitSlots (f : Matrix c n) : Models f ≃ Supported f × (Unused f → Bool) where
  toFun x := (⟨fun j => x.val j.val,fun r => by
    obtain ⟨j,h⟩ := x.property r
    exact ⟨⟨j,r,_,h⟩,h⟩⟩,fun j => x.val j.val)
  invFun y := ⟨fun j => if h : occurs f j then y.1.val ⟨j,h⟩ else y.2 ⟨j,h⟩,fun r => by
    obtain ⟨j,hj⟩ := y.1.property r
    exact ⟨j.val,by simpa only [dite_eq_left j.property] using hj⟩⟩
  left_inv x := Subtype.ext (by funext j; dsimp; split <;> rfl)
  right_inv y := Prod.ext (Subtype.ext (by funext j; simp [j.property])) (by funext j; simp [j.property])

abbrev Output (f : Complexity.SAT.CNF) := Certificates (compile (toDense (Complexity.SAT.encode f)))

noncomputable def readSlots (f : Complexity.SAT.CNF) :
    Output f ≃ Supported (incidence f) × (Unused (incidence f) → Bool) :=
  (fromFormula f).symm.trans (splitSlots _)

noncomputable def fiber (f : Complexity.SAT.CNF) (x : Supported (incidence f)) :
    {w : Output f // (readSlots f w).1=x} ≃ (Unused (incidence f) → Bool) where
  toFun w := (readSlots f w.val).2
  invFun z := ⟨(readSlots f).symm (x,z),by simp⟩
  left_inv w := Subtype.ext (by
    apply (readSlots f).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext w.property.symm rfl)
  right_inv _ := by simp

theorem multiplicity (f : Complexity.SAT.CNF) (x : Supported (incidence f)) :
    Nat.card {w : Output f // (readSlots f w).1=x}=2^Nat.card (Unused (incidence f)) := by
  rw [Nat.card_congr (fiber f x),Nat.card_fun,Nat.card_eq_fintype_card (α:=Bool)]
  rfl

theorem count (f : Complexity.SAT.CNF) : Nat.card (Output f)=
    Nat.card (Supported (incidence f))*2^Nat.card (Unused (incidence f)) := by
  rw [Nat.card_congr (readSlots f),Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α:=Bool)]
  rfl

/-- Arbitrary weights on supported assignments can be combined with independent unused-bit weights. -/
theorem weighted {R : Type*} [CommSemiring R] (f : Complexity.SAT.CNF)
    (W : Supported (incidence f) → R) (U : Unused (incidence f) → Bool → R) :
    let : Fintype (Supported (incidence f)) := Fintype.ofFinite _
    let : Fintype (Output f) := Fintype.ofEquiv _ (readSlots f).symm
    (∑ w : Output f, W (readSlots f w).1 * ∏ j, U j ((readSlots f w).2 j)) =
      (∑ x, W x) * ∏ j, (U j false+U j true) := by
  classical
  let : Fintype (Supported (incidence f)) := Fintype.ofFinite _
  let : Fintype (Output f) := Fintype.ofEquiv _ (readSlots f).symm
  let term := fun t : Supported (incidence f) × (Unused (incidence f) → Bool) =>
    W t.1 * ∏ j, U j (t.2 j)
  change (∑ w, term (readSlots f w))=_
  rw [(readSlots f).sum_comp term,Fintype.sum_prod_type]
  simp only [term,←Finset.mul_sum,←Fintype.prod_sum,←Finset.sum_mul,Fintype.sum_bool,add_comm]

theorem unused_slots (f : Matrix c n) : Nat.card (Unused f)=n-Nat.card (Used f) := by
  simp [Unused,Used,Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

theorem occurs_iff (f : Complexity.SAT.CNF) (j : Fin (Complexity.SAT.encode f).length) :
    occurs (incidence f) j ↔ ∃ c∈f, ∃ p, (⟨j.val,p⟩ : Complexity.SAT.Literal)∈c := by
  simp only [occurs,incidence,decide_eq_true_eq]
  constructor
  · rintro ⟨r,p,h⟩
    exact ⟨f.get r,List.get_mem f r,p,h⟩
  · rintro ⟨a,mem,p,h⟩
    obtain ⟨r,eq⟩ := List.get_of_mem mem
    exact ⟨r,p,eq ▸ h⟩

/-- One satisfying assignment on the occurring variable, and five unconstrained slots in the six-bit encoding. -/
theorem positive_unit : Nat.card (Output [[⟨0,true⟩]])=32 := by
  rw [Nat.card_congr (fromFormula [[⟨0,true⟩]]).symm]
  let f : Complexity.SAT.CNF := [[⟨0,true⟩]]
  let (x : Fin (Complexity.SAT.encode f).length → Bool) : Decidable (models (incidence f) x) := by
    unfold models; infer_instance
  change Nat.card (Models (incidence f))=32
  rw [Nat.card_eq_fintype_card]
  decide


end D5.S3.Geometry.AngularReadouts.KleinOctantSATPadding
