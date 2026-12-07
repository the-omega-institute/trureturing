/- GID: D5/S3/Geometry/AngularReadouts/DiagonalSlotTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/DiagonalSlotTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marking only slot (0,0) realizes a nine-state equality interaction, including between the exposed ends of a guarded triple. -/
import D5.S3.Geometry.AngularReadouts.FreeSlotPrefixSum

namespace D5.S3.Geometry.AngularReadouts.DiagonalSlotTransfer
open IntervalSlotReader FreeSlotPrefixSum
set_option autoImplicit false

abbrev Color := Fin 9
variable {R : Type*} [CommRing R]

def kernel (z : R) (a b : Color) : R := 7 + if a=b then z else 0

private theorem counts : ∀ a b : Color,
    ((Finset.univ : Finset Gate).filter (fun g => accumulate a g=b ∧ slot g≠(0,0))).card=7 ∧
    ((Finset.univ : Finset Gate).filter (fun g => accumulate a g=b ∧ slot g=(0,0))).card=
      (if a=b then 1 else 0) := by decide

theorem diagonal_step (z : R) (a b : Color) :
    (∑ g : Gate, if accumulate a g=b then (if slot g=(0,0) then z else 1) else 0)=kernel z a b := by
  classical
  have split (g : Gate) : (if accumulate a g=b then (if slot g=(0,0) then z else 1) else 0) =
      (if accumulate a g=b ∧ slot g≠(0,0) then 1 else 0) +
      (if accumulate a g=b ∧ slot g=(0,0) then z else 0) := by
    by_cases e : accumulate a g=b <;> by_cases s : slot g=(0,0) <;> simp [e,s]
  simp_rw [split]
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
  simp only [Finset.sum_const,(counts a b).1,(counts a b).2,kernel]
  by_cases h : a=b <;> simp [h]

/-- The two internal boundaries of a guarded triple are uniquely determined by
    the two outer boundaries. Their window differences must be six and zero. -/
theorem guarded (z : R) (a b : Color) :
    (∑ u : Color, ∑ v : Color, if v-a=6 ∧ b-u=0 then
      kernel z a u * kernel 0 u v * kernel 0 v b else 0) = 49*kernel z a b := by
  have eq (u v : Color) : v-a=6 ∧ b-u=0 ↔ u=b ∧ v=a+6 := by
    constructor
    · rintro ⟨h,k⟩
      exact ⟨(sub_eq_zero.mp k).symm,by rw [← h]; abel⟩
    · rintro ⟨rfl,rfl⟩; simp
  simp_rw [eq]
  have flat (u v : Color) : kernel (0:R) u v=7 := by simp [kernel]
  simp only [flat]
  simp [ite_and]
  ring

end D5.S3.Geometry.AngularReadouts.DiagonalSlotTransfer
