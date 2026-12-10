/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPinnedPathWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPinnedPathWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A product of unary vertex tables pins the global reference and leaves any prescribed public activity on the paired path network. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSharedPathProduct

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPinnedPathWeights
open Finset KleinOctantSATSharedAxisFaces KleinOctantSATSharedPathProduct
open KleinOctantSATSharedPathWitnesses (Site Choices)
open KleinOctantSATAxisListPalette (Edge)
set_option autoImplicit false
variable {V E R : Type} [CommSemiring R]
abbrev MeshVertex (V E : Type) := KleinOctantSATBipyramidGluing.Vertex (Site V E ⊕ Axis) (Edge (E × Fin 3) (E × Bool))

def unary (W : V → Axis → R) : MeshVertex V E → Axis → R
  | .inl (.inl (.inl v)), x => W v x
  | .inl (.inr c), x => if x=c then 1 else 0
  | _, _ => 1

variable [Fintype V] [Fintype E] (d : E → V × V) (σ : E → Equiv.Perm Axis) (W : V → Axis → R)
private theorem term (π : Equiv.Perm Axis) (a : V → Axis) (h : Choices d σ a) :
    (∏ i,unary W i ((encode d σ (π,⟨a,h⟩)).val i)) =
      if π=Equiv.refl _ then ∏ v,W v (a v) else 0 := by
  simp only [Fintype.prod_sum_type]
  change ((∏ v,W v (π (a v)))*(∏ _ : E × Bool,(1:R)))*(∏ c : Axis,if π c=c then (1:R) else 0)*
    (∏ _ : Edge (E × Fin 3) (E × Bool) × Fin 6,(1:R))=_
  simp only [prod_const_one,mul_one]
  by_cases eq : π=Equiv.refl _
  · subst π; simp
  · obtain ⟨i,hi⟩ : ∃ i,π i≠i := by
      by_contra! fixed; exact eq (Equiv.ext fixed)
    rw [ite_eq_right eq,Finset.prod_eq_zero (i:=i) (mem_univ _) (ite_eq_right hi),mul_zero]

open scoped Classical in
theorem partition :
    (∑ z : Model d σ,∏ i,unary W i (z.val i)) =
      ∑ a : V → Axis,(multiplicity d σ a : R)*(∏ v,W v (a v)) := by
  let f := fun (π : Equiv.Perm Axis) (a : V → Axis) => if π=Equiv.refl _ then ∏ v,W v (a v) else 0
  calc
    _ = ∑ z : Model d σ, f ((encode d σ).symm z).1 (relative d σ z) := by
      apply sum_congr rfl
      intro z _
      obtain ⟨⟨π,a,h⟩,rfl⟩ := (encode d σ).surjective z
      simpa only [relative,Equiv.symm_apply_apply,f] using term d σ W π a h
    _ = _ := by
      rw [weighted]
      rw [sum_comm]
      simp [f,mul_ite]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATPinnedPathWeights
