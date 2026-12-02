/- GID: D5/S3/Topology/QuantitativeFillings/ChamberConeRepair
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/ChamberConeRepair
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.AlgebraicTopology.SimplicialComplex.Basic]
   utility: none
   digest: Chamber symmetry averages one actual cone reconstruction with incidence weights. -/

import D5.S3.Topology.QuantitativeFillings.ActualFaceRelators
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Incidence measures use unordered actual faces. Only actual vertices are finite.
All paths and counted contractions are fixed before the coefficient group. -/

set_option Elab.async false

namespace D5.S3.Topology.QuantitativeFillings.ChamberConeRepair

open BarycentricGraphDistance (Vertex oneSkeleton)
open ActualFaceRelators Quiver
open scoped BigOperators Pointwise

universe u v w
noncomputable section
local instance classicalEq (α : Type*) : DecidableEq α := Classical.decEq α

variable {V : Type u} {K : PreAbstractSimplicialComplex V}

/-- An unordered face with `k` actual vertices. -/
abbrev Faces (K : PreAbstractSimplicialComplex V) (k : ℕ) :=
  {s : Finset (Vertex K) // s.image Subtype.val ∈ K ∧ s.card = k}

instance [Fintype (Vertex K)] (k : ℕ) : Fintype (Faces K k) :=
  Fintype.ofFinite _

/-- Purity in dimension `d`: every actual face lies in a `(d+1)`-vertex face. -/
def Pure (K : PreAbstractSimplicialComplex V) (d : ℕ) : Prop :=
  ∀ s : Finset (Vertex K), s.image Subtype.val ∈ K →
    ∃ c : Faces K (d + 1), s ⊆ c.val

variable {Γ : Type w} [Group Γ] [MulAction Γ (Vertex K)]

/-- A group action preserving actual faces; inverse elements supply the converse. -/
structure SimplicialAction (K : PreAbstractSimplicialComplex V) (Γ : Type w)
    [Group Γ] [MulAction Γ (Vertex K)] : Prop where
  preserves : ∀ (a : Γ) (s : Finset (Vertex K)),
    s.image Subtype.val ∈ K → (a • s).image Subtype.val ∈ K

namespace SimplicialAction

variable (A : SimplicialAction K Γ)

/-- The induced permutation of unordered actual faces. -/
def onFaces (a : Γ) (k : ℕ) : Faces K k ≃ Faces K k where
  toFun s := ⟨a • s.val, A.preserves a s.val s.property.1,
    (Finset.card_smul_finset a s.val).trans s.property.2⟩
  invFun s := ⟨a⁻¹ • s.val, A.preserves a⁻¹ s.val s.property.1,
    (Finset.card_smul_finset a⁻¹ s.val).trans s.property.2⟩
  left_inv s := Subtype.ext (inv_smul_smul a s.val)
  right_inv s := Subtype.ext (smul_inv_smul a s.val)

@[simp] private theorem onFaces_val (a : Γ) (k : ℕ) (s : Faces K k) :
    (A.onFaces a k s).val = a • s.val := rfl

@[simp] private theorem onFaces_mul (a b : Γ) (k : ℕ) (s : Faces K k) :
    A.onFaces (a * b) k s = A.onFaces a k (A.onFaces b k s) :=
  Subtype.ext (mul_smul a b s.val)

end SimplicialAction

variable [Fintype (Vertex K)]

/-- The normalized chamber-incidence weight, with cardinality convention `k=i+1`. -/
def weight (K : PreAbstractSimplicialComplex V) [Fintype (Vertex K)]
    (d k : ℕ) (s : Faces K k) : ℚ :=
  (∑ c : Faces K (d + 1), if s.val ⊆ c.val then (1 : ℚ) else 0) /
    ((Fintype.card (Faces K (d + 1)) : ℚ) * (d + 1).choose k)

private theorem weight_nonneg (d k : ℕ) (s : Faces K k) : 0 ≤ weight K d k s := by
  unfold weight
  positivity

private theorem weight_invariant (A : SimplicialAction K Γ) (a : Γ)
    (d k : ℕ) (s : Faces K k) :
    weight K d k (A.onFaces a k s) = weight K d k s := by
  unfold weight
  congr 1
  exact Fintype.sum_equiv (A.onFaces a (d + 1)) _ _ (fun c => by
    simp only [SimplicialAction.onFaces_val, Finset.smul_finset_subset_smul_finset_iff])

private theorem subfaces_card (d k : ℕ) (hk : 0 < k) (c : Faces K (d + 1)) :
    (Finset.univ.filter (fun s : Faces K k => s.val ⊆ c.val)).card = (d + 1).choose k := by
  have hf : ∀ s ∈ c.val.powersetCard k, s.image Subtype.val ∈ K := by
    intro s hs
    have h := Finset.mem_powersetCard.mp hs
    apply (K.isRelLowerSet_faces c.property.1).2
    · exact Finset.image_subset_image h.1
    · exact Finset.image_nonempty.mpr (Finset.card_pos.mp (h.2 ▸ hk))
  calc
    _ = (c.val.powersetCard k).card := by
      apply Finset.card_bij (fun s _ => s.val)
      · intro s hs
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hs).2, s.property.2⟩
      · intro s hs t ht h
        exact Subtype.ext h
      · intro s hs
        exact ⟨⟨s, hf s hs, (Finset.mem_powersetCard.mp hs).2⟩,
          by simp [Finset.mem_powersetCard.mp hs], rfl⟩
    _ = _ := by rw [Finset.card_powersetCard, c.property.2]

private theorem sum_weight (d k : ℕ) (hk : 0 < k) (hkd : k ≤ d + 1)
    [Nonempty (Faces K (d + 1))] : ∑ s : Faces K k, weight K d k s = 1 := by
  have hc : (Fintype.card (Faces K (d + 1)) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hb : ((d + 1).choose k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkd).ne'
  unfold weight
  rw [← Finset.sum_div, Finset.sum_comm]
  have hs (c : Faces K (d + 1)) :
      (∑ s : Faces K k, if s.val ⊆ c.val then (1 : ℚ) else 0) = (d + 1).choose k := by
    rw [← Nat.cast_sum]
    norm_cast
    simpa using subfaces_card d k hk c
  simp_rw [hs]
  simp [hc, hb]

private theorem transitive_sum (A : SimplicialAction K Γ) [Fintype Γ]
    (d : ℕ) (transitive : ∀ c c' : Faces K (d + 1),
      ∃ a : Γ, A.onFaces a (d + 1) c = c')
    (F : Faces K (d + 1) → ℚ) (c₀ : Faces K (d + 1)) :
    (Fintype.card (Faces K (d + 1)) : ℚ) *
        (∑ a : Γ, F (A.onFaces a (d + 1) c₀)) =
      (Fintype.card Γ : ℚ) * ∑ c, F c := by
  have hc (c : Faces K (d + 1)) :
      (∑ a : Γ, F (A.onFaces a (d + 1) c)) =
        ∑ a : Γ, F (A.onFaces a (d + 1) c₀) := by
    obtain ⟨b, rfl⟩ := transitive c₀ c
    simp_rw [← SimplicialAction.onFaces_mul]
    exact (Equiv.mulRight b).sum_comp _
  calc
    _ = ∑ c : Faces K (d + 1), ∑ a : Γ, F (A.onFaces a (d + 1) c) := by
      simp_rw [hc]; simp
    _ = ∑ a : Γ, ∑ c : Faces K (d + 1), F (A.onFaces a (d + 1) c) :=
      Finset.sum_comm
    _ = _ := by simp_rw [fun a => (A.onFaces a (d + 1)).sum_comp F]; simp

end
end D5.S3.Topology.QuantitativeFillings.ChamberConeRepair
