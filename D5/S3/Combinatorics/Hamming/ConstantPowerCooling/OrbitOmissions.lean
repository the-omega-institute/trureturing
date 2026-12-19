/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitOmissions
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Pair avoidance forces enough labels for saturated orbit traces. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking

/-! Count the pairs that can be omitted by each possible orbit trace. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [DecidableEq V]

private theorem omission_capacity (A : Finset V) (L : Finset I) (O : I → Finset V)
    (cover : ∀ P ⊆ A, P.card = 2 → ∃ i ∈ L, P ⊆ O i) :
    A.card.choose 2 ≤ ∑ i ∈ L, (O i).card.choose 2 := by
  have sub : A.powersetCard 2 ⊆ L.biUnion (fun i => (O i).powersetCard 2) := by
    intro P hp
    obtain ⟨pa, np⟩ := mem_powersetCard.mp hp
    obtain ⟨i, hi, po⟩ := cover P pa np
    exact mem_biUnion.mpr ⟨i, hi, mem_powersetCard.mpr ⟨po, np⟩⟩
  have h := (card_le_card sub).trans card_biUnion_le
  simpa only [card_powersetCard] using h

theorem orbit_trace_labels (A : Finset V) (L : Finset I) (W : I → Finset V)
    (M : Finset (Finset V)) (k : ℕ)
    (labels : ∀ i ∈ L, W i ⊆ A ∧ (W i).card = k)
    (avoid : ∀ P ⊆ A, P.card = 2 → ∃ B ∈ M, Disjoint P B)
    (forced : ∀ B ∈ M, 2 ≤ (A \ B).card →
      k ≤ (A ∩ B).card ∧ ∃ i ∈ L, A ∩ B ⊆ W i) :
    A.card.choose 2 ≤ L.card * (A.card - k).choose 2 := by
  have cover (P : Finset V) (pa : P ⊆ A) (np : P.card = 2) :
      ∃ i ∈ L, P ⊆ A \ W i := by
    obtain ⟨B, hb, dis⟩ := avoid P pa np
    have miss : P ⊆ A \ B := fun x hx =>
      mem_sdiff.mpr ⟨pa hx, disjoint_left.mp dis hx⟩
    obtain ⟨big, i, hi, lim⟩ := forced B hb (np ▸ card_le_card miss)
    have eq := eq_of_subset_of_card_le lim ((labels i hi).2.le.trans big)
    refine ⟨i, hi, ?_⟩
    intro x hx
    rw [← eq]
    exact mem_sdiff.mpr ⟨pa hx, fun h => disjoint_left.mp dis hx (mem_inter.mp h).2⟩
  have cap := omission_capacity A L (fun i => A \ W i) cover
  have count (i : I) (hi : i ∈ L) :
      (A \ W i).card.choose 2 = (A.card - k).choose 2 := by
    rw [card_sdiff_of_subset (labels i hi).1, (labels i hi).2]
  rw [sum_congr rfl count, sum_const, smul_eq_mul] at cap
  exact cap

theorem seven_orbit_obstruction (A : Finset V) (L : Finset I) (W : I → Finset V)
    (M : Finset (Finset V)) (n : A.card = 7) (few : L.card ≤ 7)
    (labels : ∀ i ∈ L, W i ⊆ A ∧ (W i).card = 5)
    (avoid : ∀ P ⊆ A, P.card = 2 → ∃ B ∈ M, Disjoint P B)
    (forced : ∀ B ∈ M, 2 ≤ (A \ B).card →
      5 ≤ (A ∩ B).card ∧ ∃ i ∈ L, A ∩ B ⊆ W i) : False := by
  have h := orbit_trace_labels A L W M 5 labels avoid forced
  rw [n, show Nat.choose 7 2 = 21 from rfl, show Nat.choose (7 - 5) 2 = 1 from rfl,
    Nat.mul_one] at h
  omega

end CPECCBridge
