/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Tactic.Linarith]
   utility: none
   digest: Two quadratic costs for witnesses of an irregular light. -/

import D5.S3.Combinatorics.Hamming.ConstantPowerCooling.CliquePacking
import Mathlib.Tactic.Linarith

/-! Doubled costs avoid division for signed binomial arguments. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge

open Finset

private theorem consecutive (x : ℤ) : 0 ≤ x * (x - 1) := by
  rcases le_or_gt x 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  exact mul_nonneg (by omega) (by omega)

private theorem max_score {I : Type*} (S : Finset I) (q : I → ℤ)
    (size : 2 ≤ S.card) (small : S.card ≤ 3)
    (lo : ∀ i ∈ S, 2 ≤ q i)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q i + q j ≤ 10) :
    ∑ i ∈ S, q i * (q i - 1) ≤ 60 := by
  classical
  obtain ⟨i, hi, top⟩ := exists_max_image S q (card_pos.mp (by omega))
  let T := S.erase i
  have nt : T.card = S.card - 1 := card_erase_of_mem hi
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < T.card by omega)
  have upper : q i ≤ 8 := by
    obtain ⟨ne, h⟩ := mem_erase.mp hj
    have := pair i hi j h ne.symm
    have := lo j h
    omega
  let k := min (q i) (10 - q i)
  have ki := lo i hi
  have kn : 2 ≤ k := le_min ki (by omega)
  have rest : ∑ x ∈ T, q x * (q x - 1) ≤ 2 * (k * (k - 1)) := by
    calc
      _ ≤ ∑ _x ∈ T, k * (k - 1) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨ne, h⟩ := mem_erase.mp hx
        have lim := pair i hi x h ne.symm
        have xk : q x ≤ k := le_min (top x h) (by omega)
        exact mul_le_mul xk (by omega) (by have := lo x h; omega) (by omega)
      _ = (T.card : ℤ) * (k * (k - 1)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (consecutive k)
  rw [← add_sum_erase S _ hi]
  apply le_trans (add_le_add_right rest _)
  unfold k
  by_cases h : q i ≤ 5
  · rw [min_eq_left (by omega)]
    nlinarith
  rw [min_eq_right (by omega)]
  have low : 6 ≤ q i := by omega
  nlinarith

private theorem single_score (t q f : ℤ) (hf : f ≤ 11) (ht : 11 ≤ t + f)
    (edge : 19 * f - f * f - 26 ≤ q * (q - 1) - (q + t - 10) * (q + t - 11))
    (qt : 2 ≤ q) (small : t ≤ 7) :
    (t ≤ 4 → 9 ≤ q + 4 - t) ∧ (t ≤ 5 → 8 ≤ q + 4 - t) ∧
    (t ≤ 6 → 6 ≤ q + 4 - t) ∧ 5 ≤ q + 4 - t := by
  by_cases low : t ≤ 3
  · have f8 : 8 ≤ f := by omega
    have q9 : 9 ≤ q := by
      by_contra! h
      have q8 : q ≤ 8 := by omega
      have z := consecutive (q + t - 10)
      nlinarith
    omega
  have h : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · have : 9 ≤ q := by nlinarith
    omega
  · have : 9 ≤ q := by nlinarith
    omega
  · have : 8 ≤ q := by nlinarith
    omega
  · have : 8 ≤ q := by nlinarith
    omega

theorem irregular_witness_cost {I : Type*} (S : Finset I) (t q : I → ℤ) (b f C E : ℤ)
    (nonempty : S.Nonempty) (hf : f ≤ 11)
    (lo : ∀ i ∈ S, 2 ≤ q i) (cap : ∀ i ∈ S, q i + 4 - t i ≤ b)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q i + q j ≤ 10)
    (full : ∀ T ⊆ S, ∑ i ∈ T, (11 - t i) ≤ f + (T.card.choose 2 : ℤ))
    (edge : 19 * f - f * f - 26 ≤ ∑ i ∈ S,
      (q i * (q i - 1) - (q i + t i - 10) * (q i + t i - 11)))
    (costC : 2 * C = ∑ i ∈ S, (t i - 4) * (t i - 5))
    (costE : 2 * E = ∑ i ∈ S, (t i - 3) * (t i - 4)) :
    0 ≤ C ∧ 0 ≤ E ∧ (b ≤ 8 → 1 ≤ E) ∧ (b ≤ 7 → 1 ≤ C ∧ 3 ≤ E) ∧
    (b ≤ 5 → 3 ≤ C ∧ 6 ≤ E) ∧ (b ≤ 4 → 6 ≤ C ∧ 10 ≤ E) := by
  classical
  have pc (i : I) (_ : i ∈ S) : 0 ≤ (t i - 4) * (t i - 5) := by
    nlinarith only [consecutive (t i - 4)]
  have pe (i : I) (_ : i ∈ S) : 0 ≤ (t i - 3) * (t i - 4) := by
    nlinarith only [consecutive (t i - 3)]
  have cn := sum_nonneg pc
  have en := sum_nonneg pe
  by_cases high : 6 ≤ C ∧ 10 ≤ E
  · omega
  have lower (T : Finset I) (sub : T ⊆ S) :
      22 * (T.card : ℤ) ≤ 4 * (f + (T.card.choose 2 : ℤ)) + 2 * C ∧
      36 * (T.card : ℤ) ≤ 6 * (f + (T.card.choose 2 : ℤ)) + 2 * E := by
    have fc := full T sub
    have aux (a d : ℤ) (w : I → ℤ) (hw : ∀ i ∈ S, 0 ≤ w i)
        (bound : ∀ i, a ≤ d * (11 - t i) + w i) :
        a * (T.card : ℤ) ≤ d * (∑ i ∈ T, (11 - t i)) + ∑ i ∈ S, w i := by
      have h := sum_le_sum (s := T) (fun i _ => bound i)
      rw [sum_const, nsmul_eq_mul, mul_comm, sum_add_distrib, ← mul_sum] at h
      have hs := sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => hw i hi)
      exact h.trans (add_le_add le_rfl hs)
    constructor
    · have h := aux 22 4 _ pc (fun i => by nlinarith only [consecutive (t i - 6)])
      omega
    have h := aux 36 6 _ pe (fun i => by nlinarith only [consecutive (t i - 6)])
    omega
  have small : S.card ≤ 3 := by
    by_contra! h
    obtain ⟨T, sub, n⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
    have l := lower T sub
    rw [n, show Nat.choose 4 2 = 6 from rfl] at l
    omega
  have one : S.card = 1 := by
    have := card_pos.mpr nonempty
    by_contra h
    obtain ⟨T, sub, n⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
    have l := lower T sub
    rw [n, show Nat.choose 2 2 = 1 from rfl] at l
    have f8 : 8 ≤ f := by omega
    have score := max_score S q (by omega) small lo pair
    rw [sum_sub_distrib] at edge
    have corr : 0 ≤ ∑ i ∈ S, (q i + t i - 10) * (q i + t i - 11) :=
      sum_nonneg fun i _ => by nlinarith only [consecutive (q i + t i - 10)]
    nlinarith only [edge, score, corr, f8, hf]
  obtain ⟨i, rfl⟩ := card_eq_one.mp one
  have fi := full {i} (by rfl)
  simp only [sum_singleton, card_singleton, show Nat.choose 1 2 = 0 from rfl,
    Nat.cast_zero, add_zero] at fi edge costC costE
  have ci := pc i (mem_singleton_self i)
  have ei := pe i (mem_singleton_self i)
  have ti : t i ≤ 7 := by
    by_contra! h
    have h8 : 8 ≤ t i := by omega
    have : 6 ≤ C := by nlinarith only [h8, costC]
    have : 10 ≤ E := by nlinarith only [h8, costE]
    omega
  have ss := single_score (t i) (q i) f hf (by omega) edge (lo i (by simp)) ti
  have bi := cap i (by simp)
  have ge (n : ℤ) (hn : 4 ≤ n) (h : n ≤ t i) :
      (n - 4) * (n - 5) ≤ 2 * C ∧ (n - 3) * (n - 4) ≤ 2 * E := by
    by_cases eq : t i = n
    · subst n
      omega
    have := show n + 1 ≤ t i by omega
    constructor <;> nlinarith
  have h4 := ge 4 (by omega)
  have h5 := ge 5 (by omega)
  have h6 := ge 6 (by omega)
  have h7 := ge 7 (by omega)
  omega

end CPECCBridge
