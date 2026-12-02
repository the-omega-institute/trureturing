/- GID: D5/S3/Topology/StableCategory/SupportedVertexFold
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/SupportedVertexFold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dominated-vertex deletions yield a fence fixing the final support. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Topology.StableCategory.FacetClusterFold

/-! Relative face-poset fences from individual dominated-vertex deletions. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.SupportedVertexFold

open BarycentricGraphDistance (Face)
open RelativeCoverNecessity (FixedOrderMaps RelativeOrderFence)
open Relation (EqvGen ReflTransGen)
open private trans_fence from D5.S3.Topology.StableCategory.FacetClusterFold

variable {V : Type*} [DecidableEq V] (K : PreAbstractSimplicialComplex V)

/-- Nonempty ambient faces supported on selected vertices. -/
def facesOn (S : Finset V) : Set (Face K) := {F | F.val ⊆ S}

/-- The support loses one vertex, and its incident faces can be enlarged by
a retained replacement vertex. -/
def Delete (S T : Finset V) : Prop :=
  ∃ x p : V, x ∈ S ∧ p ∈ S ∧ p ≠ x ∧ T = S.erase x ∧
    ∀ F ∈ K, F ⊆ S → x ∈ F → insert p F ∈ K

private theorem fence_of_delete {S T : Finset V} (h : Delete K S T) :
    RelativeOrderFence (facesOn K S) (facesOn K T) := by
  obtain ⟨x, p, _, hp, hpx, rfl, enlarge⟩ := h
  let A := facesOn K S
  let E := facesOn K (S.erase x)
  let replace : V → V := fun v => if v = x then p else v
  let joined (F : Finset V) := F ∪ F.image replace
  have replace_fixed {F : Finset V} (hx : x ∉ F) : F.image replace = F := by
    simpa only [Finset.image_id] using
      Finset.image_congr (f := replace) (g := id) (fun v hv => by
        simp only [replace, ite_eq_right (show v ≠ x by rintro rfl; exact hx hv), id_eq])
  have joined_face (a : A) : joined a.val.val ∈ K := by
    by_cases hx : x ∈ a.val.val
    · apply (K.isRelLowerSet_faces (enlarge _ a.val.property a.property hx)).2 _ (by
        exact (K.isRelLowerSet_faces a.val.property).1.mono Finset.subset_union_left)
      apply Finset.union_subset (Finset.subset_insert _ _)
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      by_cases he : w = x
      · simpa only [replace, ite_eq_left he] using Finset.mem_insert_self p a.val.val
      · simpa only [replace, ite_eq_right he] using Finset.mem_insert_of_mem hw
    · simpa only [joined, replace_fixed hx, Finset.union_idempotent] using a.val.property
  have replaced_le (a : A) : a.val.val.image replace ⊆ S.erase x := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    by_cases he : w = x
    · simpa only [replace, ite_eq_left he] using Finset.mem_erase.mpr ⟨hpx, hp⟩
    · simpa only [replace, ite_eq_right he] using Finset.mem_erase.mpr ⟨he, a.property hw⟩
  have avoid (a : A) (he : a.val ∈ E) : x ∉ a.val.val :=
    fun hx => (Finset.mem_erase.mp (he hx)).1 rfl
  let up : FixedOrderMaps A E :=
    ⟨⟨fun a => ⟨joined a.val.val, joined_face a⟩,
      fun _ _ h => Finset.union_subset_union h (Finset.image_subset_image h)⟩,
      fun a he => Subtype.ext (by
        change a.val.val ∪ a.val.val.image replace = a.val.val
        rw [replace_fixed (avoid a he), Finset.union_idempotent])⟩
  let down : FixedOrderMaps A E :=
    ⟨⟨fun a => ⟨a.val.val.image replace,
        (K.isRelLowerSet_faces (joined_face a)).2 Finset.subset_union_right
          (Finset.image_nonempty.mpr (K.isRelLowerSet_faces a.val.property).1)⟩,
      fun _ _ h => Finset.image_subset_image h⟩,
      fun a he => Subtype.ext (replace_fixed (avoid a he))⟩
  have hup : (FixedOrderMaps.inclusion A E).val ≤ up.val := fun _ =>
    Finset.subset_union_left
  have hdown : down.val ≤ up.val := fun _ => Finset.subset_union_right
  exact ⟨down, .trans _ _ _ (.rel _ _ hup) (.symm _ _ (.rel _ _ hdown)), replaced_le⟩

/-- A sequence of dominated deletions gives an ambient fence that fixes all
faces on the final support. -/
theorem relative_fence_of_deletions {S T : Finset V} (h : ReflTransGen (Delete K) S T) :
    RelativeOrderFence (facesOn K S) (facesOn K T) := by
  have ends_in (a b : Finset V) (hpath : ReflTransGen (Delete K) a b) : b ⊆ a := by
    induction hpath with
    | refl => exact Finset.Subset.refl _
    | tail _ step ih =>
      obtain ⟨x, _, _, _, _, rfl, _⟩ := step
      exact (Finset.erase_subset _ _).trans ih
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨FixedOrderMaps.inclusion _ _, .refl _, fun s => s.property⟩
  | head step rest ih =>
      exact trans_fence (fun _ hs => hs.trans (ends_in _ _ rest))
        (fence_of_delete K step) ih

end D5.S3.Topology.StableCategory.SupportedVertexFold
