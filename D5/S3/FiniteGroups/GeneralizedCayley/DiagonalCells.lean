/- GID: D5/S3/FiniteGroups/GeneralizedCayley/DiagonalCells
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/GeneralizedCayley/DiagonalCells
   mirror-E: none(waiver:pure-finite-group-theorem)
   anchors: []
   utility: none
   digest: Equivariant diagonal cells and selection inside a subgroup. -/

import D5.S3.FiniteGroups.GeneralizedCayley.CayleyAlgebra
import D5.S3.FiniteGroups.GeneralizedCayley.StableBlock

namespace D5.S3.FiniteGroups.GeneralizedCayley

open Set Function
open D5.S3.FiniteGroups.GeneralizedCayley.Selection (Stable Cell reverseCell)

variable {G : Type*} [Group G] {α : G ≃* G} (ha : Involutive α)
variable {H : Subgroup G} (hH : AlphaInvariant α H)

def diagonalCell (α : G ≃* G) (H : Subgroup G) (x : G) : Set G :=
  (rightCoset H x ∩ iota α '' rightCoset H x) \ omega α

include ha in
lemma diagonal_stable (x : G) : Stable (iota α) (diagonalCell α H x) := by
  have hi := iota_involutive ha
  have himage (z : G) : iota α z ∈ iota α '' rightCoset H x ↔ z ∈ rightCoset H x := by
    exact (hi.injective.mem_set_image).trans Iff.rfl
  have hright (z : G) : iota α z ∈ rightCoset H x ↔ z ∈ iota α '' rightCoset H x := by
    simpa only [hi (iota α z), hi z] using (himage (iota α z)).symm
  have hW (z : G) : iota α z ∈ omega α ↔ z ∈ omega α :=
    ⟨fun hz => by
      have he := omega_fixed ha hz
      rw [hi z] at he
      exact he.symm ▸ hz,
      fun hz => by rwa [omega_fixed ha hz]⟩
  intro z
  change ((iota α z ∈ rightCoset H x ∧ iota α z ∈ iota α '' rightCoset H x) ∧ _) ↔
    ((z ∈ rightCoset H x ∧ z ∈ iota α '' rightCoset H x) ∧ _)
  rw [hright, himage]
  rw [hW]
  exact and_congr_left' and_comm

include ha in
theorem twist_diagonal (h x : G) (hh : h ∈ H) :
    twist α h '' diagonalCell α H x = diagonalCell α H (x * α h) := by
  let f := twist α h
  have hi : Injective f := fun _ _ hEq => by
    change twist α h _ = twist α h _ at hEq
    simpa only [twist_inverse] using congrArg (twist α h⁻¹) hEq
  have hpre : f ⁻¹' omega α = omega α := Set.ext (twist_omega ha h)
  have hc : f '' rightCoset H x = rightCoset H (x * α h) := twist_rightCoset h x hh
  have hci : f '' (iota α '' rightCoset H x) = iota α '' rightCoset H (x * α h) := by
    rw [image_image, ← hc, image_image]
    congr 1
    exact funext (fun z => (twist_commutes ha h z).symm)
  change f '' ((rightCoset H x ∩ iota α '' rightCoset H x) \ omega α) = _
  rw [← hpre, image_sdiff_preimage, Set.image_inter hi, hc, hci]
  rfl

include ha hH in
theorem diagonal_equiv (x y : G) (hy : y ∈ D H x) :
    ∃ e : ↥(diagonalCell α H x) ≃ ↥(diagonalCell α H y),
      ∀ z, (e z).1 = twist α (Classical.choose (twist_transitive_on_rows ha hH hy)) z.1 ∧
        (e ⟨iota α z.1, (diagonal_stable ha x z.1).2 z.2⟩).1 = iota α (e z).1 := by
  classical
  let h := Classical.choose (twist_transitive_on_rows ha hH hy)
  obtain ⟨hh, hrow⟩ := Classical.choose_spec (twist_transitive_on_rows ha hH hy)
  have he : twist α h '' diagonalCell α H x = diagonalCell α H y := by
    rw [twist_diagonal ha h x hh]
    unfold diagonalCell
    rw [← twist_rightCoset h x hh, hrow]
  have hi : Injective (twist α h) := fun _ _ hEq => by
    simpa only [twist_inverse] using congrArg (twist α h⁻¹) hEq
  have hbij : Set.BijOn (twist α h) (diagonalCell α H x) (diagonalCell α H y) :=
    ⟨fun _ hz => he ▸ mem_image_of_mem _ hz, hi.injOn, fun _ hz => he.symm ▸ hz⟩
  exact ⟨hbij.equiv, fun z => ⟨rfl, (twist_commutes ha h z.1).symm⟩⟩

include ha hH in
theorem select_internal [Fintype G] (a : ℕ) :
    (∃ S ⊆ (H : Set G) \ omega α, Stable (iota α) S ∧ S.ncard = a) ↔
      a ≤ ((H : Set G) \ omega α).ncard ∧
        (a % 2 = 0 ∨ Nonempty (Set.inter (H : Set G) (Omega α))) := by
  have hW (z : G) : iota α z ∈ omega α ↔ z ∈ omega α := by
    constructor
    · intro hz
      have h := omega_fixed ha hz
      rw [iota_involutive ha z] at h
      exact h.symm ▸ hz
    · intro hz
      rwa [omega_fixed ha hz]
  have hs : Stable (iota α) ((H : Set G) \ omega α) := fun z => by
    change (iota α z ∈ H ∧ iota α z ∉ omega α) ↔ (z ∈ H ∧ z ∉ omega α)
    rw [iota_mem_iff ha hH z, hW z]
  rw [D5.S3.FiniteGroups.GeneralizedCayley.Selection.invariant_subset_iff (iota_involutive ha) hs]
  have hfix : (∃ z ∈ (H : Set G) \ omega α, iota α z = z) ↔
      Nonempty (Set.inter (H : Set G) (Omega α)) := by
    constructor
    · rintro ⟨z, ⟨hz, hzw⟩, hf⟩
      exact ⟨⟨z, hz, fixed_iff.mp hf, hzw⟩⟩
    · rintro ⟨⟨z, hz, hf, hw⟩⟩
      exact ⟨z, ⟨hz, hw⟩, fixed_iff.mpr hf⟩
  rw [hfix]

end D5.S3.FiniteGroups.GeneralizedCayley
