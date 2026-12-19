/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionCompletion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Free involutions force unique completion of large linear packings. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.ReplicationTen
import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CompletionRigidity

/-! Completion by inserting disjoint orbits, following Research 23. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [DecidableEq V]

private theorem adjoin_block (C : Finset (Finset V)) (B : Finset V)
    (hk : ∀ A ∈ C, A.card = 11)
    (hl : ∀ ⦃A D : Finset V⦄, A ∈ C → D ∈ C → A ≠ D → (A ∩ D).card ≤ 1)
    (hb : B.card = 11) (ok : ∀ A ∈ C, (A ∩ B).card ≤ 1) :
    B ∉ C ∧ (insert B C).card = C.card + 1 ∧
      (∀ A ∈ insert B C, A.card = 11) ∧
      (∀ ⦃A D : Finset V⦄, A ∈ insert B C → D ∈ insert B C → A ≠ D → (A ∩ D).card ≤ 1) := by
  have fresh : B ∉ C := fun h => by simpa [hb] using ok B h
  refine ⟨fresh, card_insert_of_notMem fresh, ?_, ?_⟩
  · intro A ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hb
    · exact hk A ha
  · intro A D ha hd ne
    rcases mem_insert.mp ha with rfl | oldA
    · rw [inter_comm]
      exact ok D ((mem_insert.mp hd).resolve_left (Ne.symm ne))
    rcases mem_insert.mp hd with rfl | oldD
    · exact ok A oldA
    · exact hl oldA oldD ne

variable [Fintype V]

theorem free_involution_completion (hv : Fintype.card V = 112)
    (C : Finset (Finset V)) (hk : ∀ B ∈ C, B.card = 11)
    (hl : ∀ ⦃A B : Finset V⦄, A ∈ C → B ∈ C → A ≠ B → (A ∩ B).card ≤ 1)
    (lo : 104 ≤ C.card) (hi : C.card ≤ 112)
    (f : V → V) (inv : Function.Involutive f)
    (free : ∀ x, f x ≠ x) (act : ∀ B ∈ C, B.image f ∈ C) :
    ∃ D : Finset (Finset V), C ⊆ D ∧ D.card = 112 ∧
      (∀ B ∈ D, B.card = 11) ∧
      (∀ ⦃A B : Finset V⦄, A ∈ D → B ∈ D → A ≠ B → (A ∩ B).card ≤ 1) ∧
      (∀ B ∈ D, B.image f ∈ D) ∧
      ∀ E : Finset (Finset V), C ⊆ E → E.card = 112 →
        (∀ B ∈ E, B.card = 11) →
        (∀ ⦃A B : Finset V⦄, A ∈ E → B ∈ E → A ≠ B → (A ∩ B).card ≤ 1) → D = E := by
  have rigid (D E : Finset (Finset V)) (cd : C ⊆ D) (ce : C ⊆ E)
      (nd : D.card = 112) (ne : E.card = 112)
      (sd : ∀ B ∈ D, B.card = 11) (se : ∀ B ∈ E, B.card = 11)
      (ld : ∀ ⦃A B : Finset V⦄, A ∈ D → B ∈ D → A ≠ B → (A ∩ B).card ≤ 1)
      (le : ∀ ⦃A B : Finset V⦄, A ∈ E → B ∈ E → A ≠ B → (A ∩ B).card ≤ 1) : D = E := by
    apply unique_completion (k := 11) (by decide) hv D E (nd.trans hv.symm)
      (ne.trans hv.symm) sd se ld le
    have h : D \ E ⊆ D \ C := fun _ hx => mem_sdiff.mpr
      ⟨(mem_sdiff.mp hx).1, fun h => (mem_sdiff.mp hx).2 (ce h)⟩
    have bound := card_le_card h
    rw [card_sdiff_of_subset cd] at bound
    omega
  suffices ∃ D : Finset (Finset V), C ⊆ D ∧ D.card = 112 ∧
      (∀ B ∈ D, B.card = 11) ∧
      (∀ ⦃A B : Finset V⦄, A ∈ D → B ∈ D → A ≠ B → (A ∩ B).card ≤ 1) ∧
      (∀ B ∈ D, B.image f ∈ D) by
    obtain ⟨D, cd, nd, sd, ld, fd⟩ := this
    exact ⟨D, cd, nd, sd, ld, fd, fun E ce ne se le => rigid D E cd ce nd ne sd se ld le⟩
  by_cases full : C.card = 112
  · exact ⟨C, Subset.rfl, full, hk, hl, act⟩
  obtain ⟨B, hb, hf, dis, ok⟩ := free_involution_pair hv C hk hl lo (by omega) f inv free act
  obtain ⟨fresh, n, s, l⟩ := adjoin_block C B hk hl hb (fun A h => (ok A h).1)
  have empty : B ∩ B.image f = ∅ := disjoint_iff_inter_eq_empty.mp dis
  have small : C.card ≤ 110 := by
    by_contra bad
    obtain ⟨_, m, t, u⟩ := adjoin_block C (B.image f) hk hl hf (fun A h => (ok A h).2)
    have eq := rigid _ _ (subset_insert B C) (subset_insert (B.image f) C)
      (by omega) (by omega) s t l u
    have mem := mem_insert_self B C
    rw [eq] at mem
    have fixed := (mem_insert.mp mem).resolve_right fresh
    rw [← fixed, inter_self] at empty
    simp [empty] at hb
  obtain ⟨_, m, t, u⟩ := adjoin_block (insert B C) (B.image f) s l hf (by
    intro A ha
    rcases mem_insert.mp ha with h | h
    · simp [h, empty]
    · exact (ok A h).2)
  have closed : ∀ A ∈ insert (B.image f) (insert B C),
      A.image f ∈ insert (B.image f) (insert B C) := by
    intro A ha
    rcases mem_insert.mp ha with h | h
    · have ff : f ∘ f = id := funext inv
      simp [h, image_image, ff]
    rcases mem_insert.mp h with h | h
    · simp [h]
    · exact mem_insert_of_mem (mem_insert_of_mem (act A h))
  obtain ⟨D, sub, nd, sd, ld, fd, _⟩ :=
    free_involution_completion hv _ t u (by omega) (by omega) f inv free closed
  exact ⟨D, fun _ h => sub (mem_insert_of_mem (mem_insert_of_mem h)), nd, sd, ld, fd⟩
termination_by 112 - C.card
decreasing_by omega

end CPECCBridge
