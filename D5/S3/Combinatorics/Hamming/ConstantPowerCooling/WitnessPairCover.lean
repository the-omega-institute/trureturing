/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Tactic.Ring]
   utility: none
   digest: Ordered pair coverage gives the corrected irregular light costs. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.WitnessCost
import Mathlib.Tactic.Ring

/-! Count pairs touching full points, allowing repeated traces. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

variable {V I : Type*} [DecidableEq V]

private def touching (A F : Finset V) := A.offDiag \ (A \ F).offDiag

private theorem ordered_count (A : Finset V) :
    (A.offDiag.card : ℤ) = A.card * ((A.card : ℤ) - 1) := by
  rw [offDiag_card, Nat.cast_sub (by
    by_cases h : A.card = 0
    · simp [h]
    exact Nat.le_mul_of_pos_left _ (by omega)), Nat.cast_mul]
  ring

private theorem touching_count (A F : Finset V) :
    ((touching A F).card : ℤ) = A.card * ((A.card : ℤ) - 1) -
      (A \ F).card * (((A \ F).card : ℤ) - 1) := by
  have sub : (A \ F).offDiag ⊆ A.offDiag := by
    intro e he
    obtain ⟨a, b, ne⟩ := mem_offDiag.mp he
    exact mem_offDiag.mpr ⟨(mem_sdiff.mp a).1, (mem_sdiff.mp b).1, ne⟩
  unfold touching
  rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub), ordered_count, ordered_count]

theorem witness_cost_from_cover (N F : Finset V) (J S : Finset I) (A : I → Finset V)
    (t q : I → ℤ) (b f C E : ℤ)
    (n : N.card = 11) (sub : F ⊆ N) (nf : (F.card : ℤ) = f)
    (blocks : J.card = 97) (witnesses : S ⊆ J) (nonempty : S.Nonempty)
    (mass : ∑ i ∈ J, ((A i).card : ℤ) ≤ 110 + f)
    (cover : ∀ x ∈ F, ∀ y ∈ N, x ≠ y → ∃ i ∈ J, x ∈ A i ∧ y ∈ A i)
    (ordinary : ∀ i ∈ J, i ∉ S → 1 ≤ (A i).card ∧ (A i).card ≤ 2)
    (size : ∀ i ∈ S, ((A i).card : ℤ) = q i + 1)
    (deficient : ∀ i ∈ S, ((A i \ F).card : ℤ) = q i + t i - 10)
    (lo : ∀ i ∈ S, 2 ≤ q i) (cap : ∀ i ∈ S, q i + 4 - t i ≤ b)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q i + q j ≤ 10)
    (full : ∀ T ⊆ S, ∑ i ∈ T, (11 - t i) ≤ f + (T.card.choose 2 : ℤ))
    (costC : 2 * C = ∑ i ∈ S, (t i - 4) * (t i - 5))
    (costE : 2 * E = ∑ i ∈ S, (t i - 3) * (t i - 4)) :
    0 ≤ C ∧ 0 ≤ E ∧ (b ≤ 8 → 1 ≤ E) ∧ (b ≤ 7 → 1 ≤ C ∧ 3 ≤ E) ∧
    (b ≤ 5 → 3 ≤ C ∧ 6 ≤ E) ∧ (b ≤ 4 → 6 ≤ C ∧ 10 ≤ E) := by
  classical
  have fn := card_le_card sub
  refine irregular_witness_cost S t q b f C E nonempty (by omega) lo cap pair full ?_ costC costE
  have inc : touching N F ⊆ J.biUnion (fun i => touching (A i) F) := by
    rintro ⟨x, y⟩ h
    obtain ⟨hn, hd⟩ := mem_sdiff.mp h
    obtain ⟨xn, yn, ne⟩ := mem_offDiag.mp hn
    have ends : x ∈ F ∨ y ∈ F := by
      by_contra! bad
      exact hd (mem_offDiag.mpr ⟨mem_sdiff.mpr ⟨xn, bad.1⟩, mem_sdiff.mpr ⟨yn, bad.2⟩, ne⟩)
    have both : ∃ i ∈ J, x ∈ A i ∧ y ∈ A i := by
      rcases ends with xf | yf
      · exact cover x xf y yn ne
      obtain ⟨i, hi, yi, xi⟩ := cover y yf x xn (Ne.symm ne)
      exact ⟨i, hi, xi, yi⟩
    obtain ⟨i, hi, xi, yi⟩ := both
    refine mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨xi, yi, ne⟩, ?_⟩⟩
    intro hxy
    obtain ⟨xa, ya, _⟩ := mem_offDiag.mp hxy
    exact ends.elim (mem_sdiff.mp xa).2 (mem_sdiff.mp ya).2
  have lower : ((touching N F).card : ℤ) ≤ ∑ i ∈ J, ((touching (A i) F).card : ℤ) := by
    exact_mod_cast (card_le_card inc).trans card_biUnion_le
  rw [touching_count, card_sdiff_of_subset sub, Nat.cast_sub fn, nf, n] at lower
  let score (i : I) := q i * (q i - 1) - (q i + t i - 10) * (q i + t i - 11)
  have upper : (∑ i ∈ J, ((touching (A i) F).card : ℤ)) ≤
      ∑ i ∈ J, (2 * (((A i).card : ℤ) - 1) + if i ∈ S then score i else 0) := by
    apply sum_le_sum
    intro i hi
    by_cases h : i ∈ S
    · rw [if_pos h, touching_count, size i h, deficient i h]
      unfold score
      exact le_of_eq (by ring)
    rw [if_neg h, add_zero]
    have bound : (touching (A i) F).card ≤ (A i).offDiag.card :=
      card_le_card sdiff_subset
    have bound' : ((touching (A i) F).card : ℤ) ≤ ((A i).offDiag.card : ℤ) :=
      by exact_mod_cast bound
    rw [ordered_count] at bound'
    obtain ⟨a, b'⟩ := ordinary i hi h
    have cases : (A i).card = 1 ∨ (A i).card = 2 := by omega
    rcases cases with e | e <;> rw [e] at bound' ⊢ <;> norm_num at bound' ⊢ <;> omega
  have eq : J.filter (fun i => i ∈ S) = S := by
    ext i
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨witnesses h, h⟩⟩
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, blocks,
    ← sum_filter, eq] at upper
  norm_num at upper lower
  change 19 * f - f * f - 26 ≤ ∑ i ∈ S, score i
  nlinarith only [lower, upper, mass]

end CPECCBridge
