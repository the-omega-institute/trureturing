/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantColorLayerWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantColorLayerWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Without observations the decision formula counts independent sets separately in each color layer. Its weighted enumerator factors over any commutative semiring. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantColorTwoSAT

namespace D5.S3.Geometry.AngularReadouts.KleinOctantColorLayerWeights
open KleinOctantThirdsLink KleinOctantColorTwoSAT ColorFacePropagation ColorFaceTwoSAT
set_option autoImplicit false
open scoped BigOperators

def independent (k : Color) (b : Vertex → Bool) :=
  ∀ e : Edge, (forbid e).2.2=k → b (forbid e).1=false ∨ b (forbid e).2.1=false

private theorem empty_formula : formula graph (bans ∅)=graph.image conflict := by
  have no_step : step graph ∅=∅ := by
    ext p; simp [step,consequences,forced]
  have stop (t : ℕ) : rounds graph t ∅=∅ := by cases t <;> simp [rounds,no_step]
  simp [formula,bans,close,stop]

theorem models_iff (a : Color → Vertex → Bool) :
    models (formula graph (bans ∅)) (fun p => a p.2 p.1) ↔ ∀ k, independent k (a k) := by
  rw [empty_formula]
  constructor
  · intro h k e he
    subst k
    exact h (conflict (ends e)) (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  · intro h c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
    exact h _ e rfl

variable {R : Type*} [CommSemiring R]
def layerWeight (W : Color → Vertex → Bool → R) (k : Color) (b : Vertex → Bool) :=
  ∏ v, W k v (b v)

noncomputable def layerSum (W : Color → Vertex → Bool → R) (k : Color) : R := by
  classical exact ∑ b : Vertex → Bool, if independent k b then layerWeight W k b else 0

noncomputable def modelSum (W : Color → Vertex → Bool → R) : R := by
  classical exact ∑ a : Color → Vertex → Bool,
    if models (formula graph (bans ∅)) (fun p => a p.2 p.1) then ∏ k, layerWeight W k (a k) else 0

theorem factor (W : Color → Vertex → Bool → R) : modelSum W=∏ k, layerSum W k := by
  classical
  unfold modelSum layerSum
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [models_iff]
  by_cases h : ∀ k, independent k (a k)
  · simp [h]
  · obtain ⟨k,hk⟩ := not_forall.mp h
    rw [ite_eq_right h]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

end D5.S3.Geometry.AngularReadouts.KleinOctantColorLayerWeights
