/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Paired incidences force rectangle signs and at most 94 block slots. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.BiplaneDeletion

/-! The incidence containment argument from Research 23, comment 7769598574. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane

open Finset

variable {V : Type*}

theorem paired_signs (M : List ℕ) (R : Finset ℕ) (B : ℕ → ZMod 2 → Set V) (P : ℕ → ZMod 2 → V)
    (sep : ∀ c d, c < d → d < 56 → ∀ u v, P c u ≠ P d v)
    (lin : ∀ a ∈ R, ∀ b ∈ R, a < b → ∀ t x y,
      x ∈ B a 0 → y ∈ B a 0 → x ∈ B b t → y ∈ B b t → x = y)
    (matchings : ∀ i ∈ R, ∀ j : ℕ, j < 56 → (M[i]?.getD 0).testBit (55 - j) = true →
      ∃ z : ZMod 2, ∀ t, P j (z + t) ∈ B i t) :
    SignsAfter M ((range 56) \ R).toList := by
  classical
  have pick (i j : ℕ) : ∃ z : ZMod 2, i ∈ R → j < 56 →
      (M[i]?.getD 0).testBit (55 - j) = true → ∀ t, P j (z + t) ∈ B i t := by
    by_cases h : i ∈ R ∧ j < 56 ∧ (M[i]?.getD 0).testBit (55 - j) = true
    · obtain ⟨z, hz⟩ := matchings i h.1 j h.2.1 h.2.2
      exact ⟨z, fun _ _ _ => hz⟩
    · exact ⟨0, fun hi hj he => False.elim (h ⟨hi, hj, he⟩)⟩
  choose s hs using pick
  refine ⟨fun n => s (n / 56) (n % 56), ?_⟩
  rintro ⟨a,b,c,d⟩ h ha hb
  simp only [supported, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ab, b56, cd, d56⟩, cells⟩ := h
  have c56 := lt_trans cd d56
  have active (i : ℕ) (hi : i < 56) (hn : i ∉ ((range 56) \ R).toList) : i ∈ R := by
    simpa [mem_sdiff, hi] using hn
  have ar := active a (lt_trans ab b56) ha
  have br := active b b56 hb
  have row (i j : ℕ) (hj : j < 56) : (56*i+j) / 56 = i := by omega
  have col (i j : ℕ) (hj : j < 56) : (56*i+j) % 56 = j := by omega
  simp only [corners, List.all_cons, List.all_nil, Bool.and_eq_true, and_true,
    row a c c56, row a d d56, row b c c56, row b d d56,
    col a c c56, col a d d56, col b c c56, col b d d56] at cells
  obtain ⟨ac, ad, bc, bd⟩ := cells
  simp only [corners, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    row a c c56, row a d d56, row b c c56, row b d d56,
    col a c c56, col a d d56, col b c c56, col b d d56]
  have parity : ∀ u v w z : ZMod 2, u + (v + (w + z)) ≠ 1 →
      ∃ t, w + t = u ∧ z + t = v := by decide
  by_contra bad
  obtain ⟨t, e, g⟩ := parity _ _ _ _ bad
  apply sep c d cd d56 (s a c) (s a d)
  apply lin a ar b br ab t
  · simpa using hs a c ar c56 ac 0
  · simpa using hs a d ar d56 ad 0
  · rw [← e]
    exact hs b c br c56 bc t
  · rw [← g]
    exact hs b d br d56 bd t

theorem paired_bound (M : List ℕ)
    (listed : M = supportA ∨ M = supportB ∨ M = supportC ∨ M = supportD ∨ M = supportE)
    (R : Finset ℕ) (B : ℕ → ZMod 2 → Set V) (P : ℕ → ZMod 2 → V)
    (sep : ∀ c d, c < d → d < 56 → ∀ u v, P c u ≠ P d v)
    (lin : ∀ a ∈ R, ∀ b ∈ R, a < b → ∀ t x y,
      x ∈ B a 0 → y ∈ B a 0 → x ∈ B b t → y ∈ B b t → x = y)
    (matchings : ∀ i ∈ R, ∀ j : ℕ, j < 56 → (M[i]?.getD 0).testBit (55 - j) = true →
      ∃ z : ZMod 2, ∀ t, P j (z + t) ∈ B i t)
    (rows : R ⊆ range 56) : 2 * R.card ≤ 94 := by
  by_contra bad
  have signed := paired_signs M R B P sep lin matchings
  have few : ((range 56) \ R).toList.length ≤ 8 := by
    rw [length_toList, card_sdiff_of_subset rows, card_range]
    omega
  obtain ⟨a,b,c,d,e⟩ := eight_deletions _ few (by
    intro i hi
    exact mem_range.mp (mem_sdiff.mp (mem_toList.mp hi)).1)
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · exact a signed
  · exact b signed
  · exact c signed
  · exact d signed
  · exact e signed

end CPECCBridge.Biplane
