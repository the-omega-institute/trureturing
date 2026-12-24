/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTriangle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/FixedTriangle
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cross-orbit avoidance forces a fixed triangle and a further shadow edge. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.Shadows

/-! A fixed triangle from avoiding one point in each moving orbit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V : Type*} [DecidableEq V]

private theorem fixed_count (A F R : Finset V) (n : A.card = 9)
    (nr : R.card = 7) (sub : A \ F ⊆ R) :
    2 ≤ (A ∩ F).card ∧ (∀ x ∈ R, x ∉ A → 3 ≤ (A ∩ F).card) := by
  have := card_sdiff_add_card_inter A F
  have := card_le_card sub
  refine ⟨by omega, ?_⟩
  intro x hx ha
  have strict : A \ F ⊂ R :=
    ⟨sub, fun h => ha (mem_sdiff.mp (h hx)).1⟩
  have := card_lt_card strict
  omega

theorem fixed_triangle_extra_edge (P : Finset (Finset V)) (F R S : Finset V)
    (nr : R.card = 7) (ns : S.card = 7)
    (shape : ∀ A ∈ P, A.card = 9 ∧ (A \ F ⊆ R ∨ A \ F ⊆ S))
    (avoid : ∀ x ∈ R, ∀ y ∈ S, ∃ A ∈ P, x ∉ A ∧ y ∉ A)
    (active : 4 ≤ (F ∩ P.biUnion id).card) :
    ∃ T ⊆ F, T.card = 3 ∧ (Shadow P).IsClique (↑T : Set V) ∧
      ∃ u ∈ F, u ∉ T ∧ ∃ v ∈ F, (Shadow P).Adj u v := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨A, ha, xa, ya⟩ := avoid x hx y hy
  obtain ⟨n, cases⟩ := shape A ha
  have three : 3 ≤ (A ∩ F).card := by
    rcases cases with r | s
    · exact (fixed_count A F R n nr r).2 x hx xa
    exact (fixed_count A F S n ns s).2 y hy ya
  obtain ⟨T, ht, nt⟩ := exists_subset_card_eq three
  refine ⟨T, ht.trans inter_subset_right, nt, ?_, ?_⟩
  · intro a h₁ b h₂ ne
    exact ⟨ne, A, ha, (mem_inter.mp (ht h₁)).1, (mem_inter.mp (ht h₂)).1⟩
  have outside : ¬ F ∩ P.biUnion id ⊆ T := by
    intro h
    have := card_le_card h
    omega
  obtain ⟨u, hu, ut⟩ := not_subset.mp outside
  obtain ⟨uf, up⟩ := mem_inter.mp hu
  obtain ⟨B, hb, ub⟩ := mem_biUnion.mp up
  obtain ⟨m, cases⟩ := shape B hb
  have two : 2 ≤ (B ∩ F).card := by
    rcases cases with r | s
    · exact (fixed_count B F R m nr r).1
    exact (fixed_count B F S m ns s).1
  have pos : 0 < ((B ∩ F).erase u).card := by
    have ui : u ∈ B ∩ F := mem_inter.mpr ⟨ub, uf⟩
    rw [card_erase_of_mem ui]
    omega
  obtain ⟨v, hv⟩ := card_pos.mp pos
  obtain ⟨ne, h⟩ := mem_erase.mp hv
  exact ⟨u, uf, ut, v, (mem_inter.mp h).2, ne.symm, B, hb, ub, (mem_inter.mp h).1⟩

end CPECCBridge
