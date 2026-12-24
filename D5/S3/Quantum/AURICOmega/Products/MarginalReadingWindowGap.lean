/- GID: D5/S3/Quantum/AURICOmega/Products/MarginalReadingWindowGap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/MarginalReadingWindowGap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Outside the windows 2^k - 3 <= N <= 2^k the rank bound improves by 4^(N/2 + 1). -/

import D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit
import D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting

/-! A gap above the rank bound outside the windows `2 ^ k - 3 ≤ N ≤ 2 ^ k`.

The bound `1 + 2 ^ (N - 1) * rankFactor N` for the rank of a fair law with nonnegative flip
values is attained exactly when `2 ^ k ≤ N + 3` and `N ≤ 2 ^ k` for some `k ≥ 2`. For all other
`N ≥ 1` the rank is at least `1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)`; the added term is
`2 ^ (N + 2)` for even `N` and `2 ^ (N + 1)` for odd `N`.

Suppose the rank is smaller. Then the sets of positive weight with more than `N / 2` cells have
one of the tight sizes above `N / 2`, and their total deficit is less than the weight of the empty
set. So their code span `K` consists of sets of positive weight, and each nonempty member of `K`
has `N / 2` cells or a tight size. Fairness and the count of the sizes in `K` together give
`∑ S ∈ K \ {∅}, (2 |S| - N) = N`. As `K` has a power of two members and all or half of them have
even size, this puts `N` in a window, or `N ≡ 1 (mod 4)` and all members of `K` have even size;
in the latter case the members of `K` alone make the rank too large. -/

noncomputable section

open scoped InnerProductSpace Quaternion symmDiff Finset

namespace D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap

open D5.S3.Quantum.AURICOmega.Products.MarginalReading
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingClassification
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingFeatureRank
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingWeightBounds
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingRankBound
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingDeficit
open D5.S3.Quantum.AURICOmega.Products.MarginalReadingCodeCounting

variable {N : ℕ}

/-- Above `N / 2` the comparison weight is nonnegative. -/
private theorem dualWeight_nonneg {k : ℕ} (hk : N < 2 * k) : 0 ≤ dualWeight N k := by
  refine mul_nonneg (by positivity) ?_
  unfold dualParity
  rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> split_ifs <;> omega

/-- For nonnegative flip values and total weight one the empty set has positive weight. -/
private theorem empty_pos {c : Finset (Fin N) → ℝ} (h1 : ∑ S, c S = 1)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) : 0 < c ∅ := by
  have h := (one_le_two_pow_mul_empty h1 hf).1
  exact (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < 2 ^ N)).mp (by linarith)

/-- Fairness bounds `N` by the sum of `2 |S| - N` over the sets of positive weight with more than
`N / 2` cells. -/
private theorem le_sum_large (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    (N : ℤ) ≤ ∑ S with 0 < c S ∧ N < 2 * #S, (2 * (#S : ℤ) - N) := by
  have h1 := sum_eq_one hc ⟨0, hN⟩
  have h0 := empty_pos h1 hf
  have hfair : ∑ S, c S * (2 * (#S : ℝ) - N) = 0 := by
    have h : ∀ S, c S * (2 * (#S : ℝ) - N) = 2 * (c S * #S) - N * c S := fun S => by ring
    rw [Finset.sum_congr rfl fun S _ => h S, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_mul_card hc.sum_mem, h1]
    ring
  have hpt : ∀ S, c S * (2 * (#S : ℝ) - N) ≤ (if S = ∅ then -(N * c ∅) else 0) +
      if 0 < c S ∧ N < 2 * #S then c ∅ * (2 * (#S : ℝ) - N) else 0 := by
    intro S
    by_cases hS : S = ∅
    · subst hS
      simp [mul_comm]
    rw [ite_eq_right hS, zero_add]
    split_ifs with h
    · have h2 : (N : ℝ) < 2 * #S := by exact_mod_cast h.2
      exact mul_le_mul_of_nonneg_right (le_empty hf S) (by linarith)
    · rcases (hc.nonneg S).eq_or_lt with h' | h'
      · simp [← h']
      · have h2 : (2 * #S : ℝ) ≤ N := by exact_mod_cast not_lt.mp fun h2 => h ⟨h', h2⟩
        exact mul_nonpos_of_nonneg_of_nonpos h'.le (by linarith)
  have h := Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hpt S
  rw [hfair, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ ∅, ← Finset.sum_filter,
    ← Finset.mul_sum, ite_eq_left (Finset.mem_univ _)] at h
  have h2 : (N : ℝ) ≤ ∑ S with 0 < c S ∧ N < 2 * #S, (2 * (#S : ℝ) - N) :=
    le_of_mul_le_mul_left (by linarith) h0
  exact_mod_cast h2

/-- In a family of sets of cells that contains the empty set and is closed under symmetric
difference, the sum of `2 |S| - N` over the nonempty members is at most `N`. -/
private theorem sum_erase_le {K : Finset (Finset (Fin N))} (h0 : ∅ ∈ K)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) : ∑ S ∈ K.erase ∅, (2 * (#S : ℤ) - N) ≤ N := by
  have h1 : (2 : ℤ) * ∑ S ∈ K, (#S : ℤ) ≤ #K * N := by
    have h := two_mul_sum_card hK
    have h2 : #({a | ∃ S ∈ K, a ∈ S} : Finset (Fin N)) ≤ N := by
      simpa using Finset.card_le_univ ({a | ∃ S ∈ K, a ∈ S} : Finset (Fin N))
    exact_mod_cast h.trans_le (Nat.mul_le_mul_left _ h2)
  have h2 := Finset.add_sum_erase K (fun S => 2 * (#S : ℤ) - N) h0
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_empty] at h2 ⊢
  push_cast at h2
  linarith

/-- The code of a law whose rank exceeds `1 + 2 ^ (N - 1) * rankFactor N` by less than
`4 ^ (N / 2 + 1)`. The span `K` of the sets of positive weight with more than `N / 2` cells
consists of sets of positive weight, its nonempty members have `N / 2` cells or a tight size, and
`2 |S| - N` sums to `N` over them. -/
private theorem exists_code (hN : 1 ≤ N) {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c)
    (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A))
    (hlt : ∑ S with 0 < c S, 4 ^ #S < 1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)) :
    ∃ K : Finset (Finset (Fin N)), ∅ ∈ K ∧ (∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K) ∧
      (∀ S ∈ K, 0 < c S) ∧ (N % 4 = 2 → ∀ S ∈ K, Even #S) ∧
      (∀ S ∈ K, S ≠ ∅ → 2 * #S = N ∨ #S = N / 2 + 1 ∨ N % 4 = 1 ∧ #S = N / 2 + 2) ∧
      ∑ S ∈ K.erase ∅, (2 * (#S : ℤ) - N) = N := by
  have hle := le_empty hf
  have h0 := empty_pos (sum_eq_one hc ⟨0, hN⟩) hf
  have hU : 0 < 4 ^ (N / 2 + 1) := by positivity
  obtain ⟨β, hβU⟩ : ∃ β, 4 ^ (N / 2 + 1) = β + 1 := ⟨4 ^ (N / 2 + 1) - 1, by omega⟩
  have hβ : ∑ S with 0 < c S, 4 ^ #S ≤ 1 + 2 ^ (N - 1) * rankFactor N + β := by omega
  have hUz : (4 : ℤ) ^ (N / 2 + 1) = β + 1 := by exact_mod_cast hβU
  have hne : ∀ S : Finset (Fin N), N < 2 * #S → S ≠ ∅ := by
    rintro S hS rfl
    simp at hS
  set F : Finset (Finset (Fin N)) := {S | 0 < c S ∧ N < 2 * #S} with hF
  have hmem : ∀ S, S ∈ F ↔ 0 < c S ∧ N < 2 * #S := fun S => by simp [hF]
  have htight : ∀ S ∈ F, dualWeight N #S = 4 ^ #S := by
    intro S hS
    obtain ⟨hS, hk⟩ := (hmem S).mp hS
    by_contra h
    have h1 := dualWeight_add_le hN hk h
    have h2 := four_pow_sub_dualWeight_le hN hc hle (hf _) hβ hS (hne S hk) (dualWeight_nonneg hk)
    omega
  have hsize : ∀ S ∈ F, #S = N / 2 + 1 ∨ N % 4 = 1 ∧ #S = N / 2 + 2 := by
    intro S hS
    have h1 := (dualWeight_eq_iff hN #S).mp (htight S hS)
    have h2 := ((hmem S).mp hS).2
    omega
  have hUF : ∀ S ∈ F, 4 ^ (N / 2 + 1) ≤ 4 ^ #S := fun S hS =>
    Nat.pow_le_pow_right (by norm_num) (by have := hsize S hS; omega)
  have hdef : ∑ S ∈ F, (c ∅ - c S) < c ∅ := by
    have h1 := sum_excess_le hN hc hle (hf _) hβ (F := F)
      fun S hS => ⟨((hmem S).mp hS).1, hne S ((hmem S).mp hS).2⟩
    have h2 : ((β : ℝ) + 1) * ∑ S ∈ F, (c ∅ - c S) ≤
        ∑ S ∈ F, (4 ^ #S * c ∅ - dualWeight N #S * c S) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S hS => ?_
      have h3 : (dualWeight N #S : ℝ) = 4 ^ #S := by exact_mod_cast htight S hS
      have h4 : (β : ℝ) + 1 ≤ 4 ^ #S := by exact_mod_cast hβU ▸ hUF S hS
      rw [h3, ← mul_sub]
      exact mul_le_mul_of_nonneg_right h4 (sub_nonneg.mpr (hle S))
    exact lt_of_mul_lt_mul_left (by linarith) (by positivity : (0 : ℝ) ≤ β + 1)
  have hpos : ∀ S ∈ codeSpan F, 0 < c S := fun S hS => pos_of_mem_codeSpan hf hdef hS
  have hhalf : ∀ S ∈ codeSpan F, S ≠ ∅ → 2 * #S = N ∨ S ∈ F := by
    intro S hS hS0
    rcases lt_trichotomy (2 * #S) N with h | h | h
    · exfalso
      have h1 := dualWeight_le_neg h
      have h2 := four_pow_add_min_le hN hc hle (hf _) hβ (F := F) (u := 4 ^ (N / 2 + 1))
        (fun T hT => ⟨((hmem T).mp hT).1, htight T hT, hUF T hT⟩) (hpos S hS) hS0
        (by omega) (empty_sub_le_of_mem_codeSpan hf hS)
      have h3 : (0 : ℤ) < 4 ^ #S := by positivity
      push_cast at h2
      rw [min_eq_right (by omega)] at h2
      omega
    · exact Or.inl h
    · exact Or.inr ((hmem S).mpr ⟨hpos S hS, h⟩)
  refine ⟨codeSpan F, empty_mem_codeSpan F, symmDiff_mem_codeSpan F, hpos, ?_, ?_, ?_⟩
  · intro h2 S hS
    have h := codeSpan_subset (F := F) (K := {S ∈ Finset.univ | Even #S}) (by simp)
      (symmDiff_mem_filter_even fun _ _ _ _ => Finset.mem_univ _) (fun T hT => by
        have h3 := hsize T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff]
        omega) hS
    simpa using h
  · exact fun S hS hS0 => (hhalf S hS hS0).imp_right (hsize S)
  · refine le_antisymm (sum_erase_le (empty_mem_codeSpan F) (symmDiff_mem_codeSpan F)) ?_
    refine (le_sum_large hN hc hf).trans (Finset.sum_subset (fun S hS => ?_) ?_).le
    · exact Finset.mem_erase.mpr ⟨hne S ((hmem S).mp hS).2, subset_codeSpan F hS⟩
    · intro S hS hSF
      obtain ⟨hS0, hS⟩ := Finset.mem_erase.mp hS
      have := (hhalf S hS hS0).resolve_right hSF
      omega

/-- Counting for `N ≡ 2 (mod 4)` and `N ≡ 3 (mod 4)`: if all nonempty members of `K` have
`N / 2 + 1` cells, then `N` is `2 ^ (d + 1) - 2` or `2 ^ d - 1` according to its parity. -/
private theorem card_of_const {K : Finset (Finset (Fin N))} (h0 : ∅ ∈ K)
    (hsize : ∀ S ∈ K, S ≠ ∅ → #S = N / 2 + 1)
    (hsum : ∑ S ∈ K.erase ∅, (2 * (#S : ℤ) - N) = N) : #K * (2 - N % 2) = N + (2 - N % 2) := by
  have h1 : ∀ S ∈ K.erase ∅, 2 * (#S : ℤ) - N = ((2 - N % 2 : ℕ) : ℤ) := by
    intro S hS
    have := hsize S (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS)
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [← Finset.card_erase_add_one h0, add_mul, one_mul]
  congr 1
  exact_mod_cast hsum

/-- Counting for `N ≡ 0 (mod 4)`: if all nonempty members of `K` have `N / 2` or `N / 2 + 1`
cells, then `K` has `N` members. -/
private theorem card_of_mod_zero (hN : 1 ≤ N) (h4 : N % 4 = 0) {K : Finset (Finset (Fin N))}
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K)
    (hsize : ∀ S ∈ K, S ≠ ∅ → 2 * #S = N ∨ #S = N / 2 + 1)
    (hsum : ∑ S ∈ K.erase ∅, (2 * (#S : ℤ) - N) = N) : #K = N := by
  have h1 : ∀ S ∈ K.erase ∅, 2 * (#S : ℤ) - N = if Odd #S then 2 else 0 := by
    intro S hS
    have := hsize S (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS)
    simp only [Nat.odd_iff]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_erase _ (by simp), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have h2 := two_mul_card_odd hK
  split_ifs at h2 <;> omega

/-- Counting for `N ≡ 1 (mod 4)`: if all nonempty members of `K` have `N / 2 + 1` or `N / 2 + 2`
cells, then `2 |K| = N + 3`, or all members have even size and `3 |K| = N + 3`. -/
private theorem card_of_mod_one (h4 : N % 4 = 1) {K : Finset (Finset (Fin N))} (h0 : ∅ ∈ K)
    (hK : ∀ S ∈ K, ∀ T ∈ K, S ∆ T ∈ K)
    (hsize : ∀ S ∈ K, S ≠ ∅ → #S = N / 2 + 1 ∨ #S = N / 2 + 2)
    (hsum : ∑ S ∈ K.erase ∅, (2 * (#S : ℤ) - N) = N) :
    2 * #K = N + 3 ∨ 3 * #K = N + 3 ∧ ∀ S ∈ K, S ≠ ∅ → #S = N / 2 + 2 := by
  have h1 : ∀ S ∈ K.erase ∅, 2 * (#S : ℤ) - N = 3 - if Odd #S then 2 else 0 := by
    intro S hS
    have := hsize S (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS)
    simp only [Nat.odd_iff]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_erase _ (by simp), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  have h2 := two_mul_card_odd hK
  have h3 := Finset.card_erase_add_one h0
  split_ifs at h2 with h
  · left
    omega
  · refine Or.inr ⟨by omega, fun S hS hS0 => (hsize S hS hS0).resolve_left fun h' => ?_⟩
    exact h ⟨S, hS, Nat.odd_iff.mpr (by omega)⟩

/-- For `N ≡ 1 (mod 4)` and `N ≥ 9`, a code of sets of positive weight with `N / 3` nonempty
members, all of `N / 2 + 2` cells, makes the rank at least
`1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)`. -/
private theorem rank_of_even_code (hN : 9 ≤ N) (h4 : N % 4 = 1) {c : Finset (Fin N) → ℝ}
    {K : Finset (Finset (Fin N))} (h0 : ∅ ∈ K) (hpos : ∀ S ∈ K, 0 < c S)
    (hcard : 3 * #K = N + 3) (hsize : ∀ S ∈ K, S ≠ ∅ → #S = N / 2 + 2) :
    1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1) ≤ ∑ S with 0 < c S, 4 ^ #S := by
  have h1 : ∑ S ∈ K, 4 ^ #S = 1 + #(K.erase ∅) * 4 ^ (N / 2 + 2) := by
    rw [← Finset.add_sum_erase K _ h0, Finset.sum_congr rfl fun S hS => by
      rw [hsize S (Finset.mem_of_mem_erase hS) (Finset.ne_of_mem_erase hS)]]
    simp
  have h2 : ∑ S ∈ K, 4 ^ #S ≤ ∑ S with 0 < c S, 4 ^ #S :=
    Finset.sum_le_sum_of_subset fun S hS => by simpa using hpos S hS
  have h3 := Finset.card_erase_add_one h0
  have h5 : 4 ^ (N / 2 + 1) = 2 ^ (N - 1) * 4 := by
    rw [show N - 1 = 2 * (N / 2) by omega, pow_mul, pow_succ]
    norm_num
  have h6 : rankFactor N = 5 * N - 1 := by simp [rankFactor, h4]
  refine le_trans ?_ (h1 ▸ h2)
  rw [pow_succ 4 (N / 2 + 1), h5, h6, add_assoc, ← mul_add,
    show #(K.erase ∅) * (2 ^ (N - 1) * 4 * 4) = 2 ^ (N - 1) * (16 * #(K.erase ∅)) by ring]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1

/-- The gap outside the windows. If `N ≥ 1` and no `k ≥ 2` satisfies `2 ^ k ≤ N + 3` and
`N ≤ 2 ^ k`, the rank `∑ S with 0 < c S, 4 ^ |S|` of a fair law with nonnegative flip values
exceeds the bound `1 + 2 ^ (N - 1) * rankFactor N` by at least `4 ^ (N / 2 + 1)`. -/
theorem rank_add_gap_le (hN : 1 ≤ N) (hwin : ¬ ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k)
    {c : Finset (Fin N) → ℝ} (hc : IsFairLaw c) (hf : ∀ A, 0 ≤ mixture c 1 (signFlip A)) :
    1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1) ≤ ∑ S with 0 < c S, 4 ^ S.card := by
  have hN9 : 9 ≤ N := by
    by_contra h
    rcases le_or_gt N 4 with h' | h'
    · exact hwin ⟨2, by norm_num, by omega, by omega⟩
    · exact hwin ⟨3, by norm_num, by omega, by omega⟩
  have hout : ∀ k, 2 ^ k ≤ N + 3 → 2 ^ k < N := by
    intro k hk
    by_contra h
    refine hwin ⟨k, ?_, hk, not_lt.mp h⟩
    by_contra hk2
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) (by omega : k ≤ 1)
    omega
  by_contra hlt
  obtain ⟨K, h0, hK, hpos, heven, hsize, hsum⟩ := exists_code hN hc hf (not_le.mp hlt)
  obtain ⟨d, hd⟩ := exists_card_eq_two_pow ⟨∅, h0⟩ hK
  have hd1 := hout d
  have hd2 := hout (d + 1)
  rw [pow_succ] at hd2
  have hN4 : N % 4 = 0 ∨ N % 4 = 1 ∨ N % 4 = 2 ∨ N % 4 = 3 := by omega
  rcases hN4 with h4 | h4 | h4 | h4
  · have := card_of_mod_zero hN h4 hK (fun S hS hS0 => by have := hsize S hS hS0; omega) hsum
    omega
  · rcases card_of_mod_one h4 h0 hK (fun S hS hS0 => by have := hsize S hS hS0; omega) hsum
      with h | ⟨h, hs⟩
    · omega
    · exact hlt (rank_of_even_code hN9 h4 h0 hpos h hs)
  · have := card_of_const h0 (fun S hS hS0 => by
      have h1 := hsize S hS hS0
      have h2 := Nat.even_iff.mp (heven h4 S hS)
      omega) hsum
    rw [show N % 2 = 0 by omega] at this
    omega
  · have := card_of_const h0 (fun S hS hS0 => by have := hsize S hS hS0; omega) hsum
    rw [show N % 2 = 1 by omega] at this
    omega

/-- The gap for feature maps. If `N ≥ 1` and no `k ≥ 2` satisfies `2 ^ k ≤ N + 3` and
`N ≤ 2 ^ k`, every feature map of a nonnegative marginal reading of `N` cells into a Euclidean
space has dimension at least `1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1)`. -/
theorem rank_add_gap_le_dim (hN : 1 ≤ N) (hwin : ¬ ∃ k, 2 ≤ k ∧ 2 ^ k ≤ N + 3 ∧ N ≤ 2 ^ k)
    {κ : (Fin N → unitary ℍ[ℝ]) → (Fin N → unitary ℍ[ℝ]) → ℝ} (hκ : IsMarginalReading κ)
    (h0 : ∀ x y, 0 ≤ κ x y) {r : ℕ} {φ : (Fin N → unitary ℍ[ℝ]) → EuclideanSpace ℝ (Fin r)}
    (hφ : ∀ x y, κ x y = ⟪φ x, φ y⟫_ℝ) :
    1 + 2 ^ (N - 1) * rankFactor N + 4 ^ (N / 2 + 1) ≤ r := by
  obtain ⟨c, ⟨hc, rfl⟩, -⟩ := (isMarginalReading_iff κ).mp hκ
  exact (rank_add_gap_le hN hwin hc fun A => h0 1 (signFlip A)).trans
    ((least_feature_rank hc.nonneg).2 ⟨φ, hφ⟩)

end D5.S3.Quantum.AURICOmega.Products.MarginalReadingWindowGap
