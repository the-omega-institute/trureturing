/- GID: D5/S3/Observer/Hilbert/NymanPrimePowerGram
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanPrimePowerGram
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: [mathlib/module/Mathlib.Data.Nat.Factorization.Basic]
   utility: none
   digest: Weighted Nyman coercivity on powers of one prime. -/

import D5.S3.Observer.Hilbert.BalazardReciprocalCells
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanPrimePowerGram

open Finset
open scoped BigOperators

private theorem difference_norm_sq (x y : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ‖x - (t : ℂ) * y‖ ^ 2 ≤ (1+t) * (‖x‖ ^ 2 + t * ‖y‖ ^ 2) := by
  have hb := norm_sub_le x ((t : ℂ) * y)
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at hb
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
  refine hs.trans ?_
  nlinarith [mul_nonneg ht (sq_nonneg (‖x‖ - ‖y‖))]

private theorem sum_difference_norm_sq (K : ℕ) (y : ℕ → ℂ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ a ∈ range K, ‖y a - (t : ℂ) * (if a = 0 then 0 else y (a - 1))‖ ^ 2)
      ≤ (1+t)^2 * ∑ a ∈ range K, ‖y a‖ ^ 2 := by
  let q (a : ℕ) : ℂ := if a = 0 then 0 else y (a - 1)
  change (∑ a ∈ range K, ‖y a - (t : ℂ) * q a‖ ^ 2) ≤ _
  have hshift : (∑ a ∈ range K, ‖q a‖ ^ 2) ≤ ∑ a ∈ range K, ‖y a‖ ^ 2 := by
    cases K with
    | zero => simp
    | succ K =>
      rw [sum_range_succ', sum_range_succ _ K]
      simp [q]
  calc
    _ ≤ ∑ a ∈ range K, (1+t) * (‖y a‖ ^ 2 + t * ‖q a‖ ^ 2) :=
      sum_le_sum fun a _ => difference_norm_sq (y a) (q a) t ht
    _ = (1+t) * ((∑ a ∈ range K, ‖y a‖ ^ 2) + t * ∑ a ∈ range K, ‖q a‖ ^ 2) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum]
    _ ≤ (1+t) * ((∑ a ∈ range K, ‖y a‖ ^ 2) + t * ∑ a ∈ range K, ‖y a‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hshift ht) _)
        (by positivity)
    _ = _ := by ring

open D5.S3.Observer.Hilbert.BalazardReciprocalCells
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance

private def powerIndex {N p : ℕ} (hp : Nat.Prime p) (a : ℕ) (ha : p ^ a ≤ N) : Fin N :=
  ⟨p ^ a - 1, by have := pow_pos hp.pos a; omega⟩

private theorem powerIndex_val_succ {N p : ℕ} (hp : Nat.Prime p) (a : ℕ)
    (ha : p ^ a ≤ N) :
    (powerIndex hp a ha).val + 1 = p ^ a := Nat.sub_add_cancel (pow_pos hp.pos a)

private theorem jump_prime_succ {N p : ℕ} (hp : Nat.Prime p)
    (c : EuclideanSpace ℂ (Fin N))
    (support : ∀ i, c i ≠ 0 → ∃ b : ℕ, i.val + 1 = p ^ b)
    (a : ℕ) (ha : p ^ (a + 1) ≤ N) :
    jumpReadout N c (p ^ (a + 1)) -
      (1 / (p : ℂ)) * jumpReadout N c (p ^ a) =
      c (powerIndex hp (a + 1) ha) / ((p ^ (a + 1) : ℕ) : ℂ) := by
  classical
  let t := powerIndex hp (a + 1) ha
  have ht : t.val + 1 = p ^ (a + 1) := powerIndex_val_succ hp (a + 1) ha
  have hdiff :
      (∑ i : Fin N, if i.val + 1 ∣ p ^ (a+1) then c i else 0) -
        (∑ i : Fin N, if i.val + 1 ∣ p ^ a then c i else 0) = c t := by
    have hsingle : (∑ i : Fin N, if t = i then c i else 0) = c t := by simp
    rw [← Finset.sum_sub_distrib, ← hsingle]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : c i = 0
    · simp [hi]
    obtain ⟨b, hb⟩ := support i hi
    have hie : t = i ↔ b = a + 1 := by
      constructor
      · intro h
        have hpow : p ^ b = p ^ (a + 1) := hb.symm.trans ((congrArg (fun j : Fin N => j.val + 1) h).symm.trans ht)
        exact (pow_right_strictMono₀ hp.one_lt).injective hpow
      · intro h
        apply Fin.ext
        subst b
        omega
    simp only [hb, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    simp only [hie]
    split_ifs <;> first | omega | simp_all
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha' : (p : ℂ) ^ a ≠ 0 := pow_ne_zero _ hp'
  unfold jumpReadout
  simp only [Nat.cast_pow]
  rw [← hdiff]
  rw [pow_succ]
  field_simp
  ring

private theorem jump_prime_zero {N p : ℕ} (hp : Nat.Prime p)
    (c : EuclideanSpace ℂ (Fin N)) (h : p ^ 0 ≤ N) :
    jumpReadout N c (p ^ 0) = c (powerIndex hp 0 h) := by
  let t := powerIndex hp 0 h
  have ht : t.val + 1 = 1 := by simpa using powerIndex_val_succ hp 0 h
  have hsingle : (∑ i : Fin N, if t = i then c i else 0) = c t := by simp
  simp only [pow_zero, jumpReadout, Nat.cast_one, div_one]
  rw [← hsingle]
  apply sum_congr rfl
  intro i _
  have hiff : i.val + 1 ∣ 1 ↔ t = i := by
    rw [Nat.dvd_one]
    constructor
    · intro h
      apply Fin.ext
      omega
    · intro h
      simpa [← h] using ht
  simp only [hiff]

private theorem jump_subsequence_bound {N p : ℕ} (hp : Nat.Prime p)
    (c : EuclideanSpace ℂ (Fin N)) (K : ℕ) :
    (∑ a ∈ range K, ‖jumpReadout N c (p ^ a)‖ ^ 2) ≤
      5 * ‖synthesis N c‖ ^ 2 := by
  have h := synthesis_jump_energy N c
  let f (a : ℕ) := p ^ a - 1
  have hinj : Function.Injective f := by
    intro a b e
    apply (pow_right_strictMono₀ hp.one_lt).injective
    have ha := pow_pos hp.pos a
    have hb := pow_pos hp.pos b
    change p ^ a - 1 = p ^ b - 1 at e
    change p ^ a = p ^ b
    omega
  have hm (a : ℕ) : f a + 1 = p ^ a := Nat.sub_add_cancel (pow_pos hp.pos a)
  calc
    _ = ∑ a ∈ (range K).image f, ‖jumpReadout N c (a + 1)‖ ^ 2 := by
      rw [sum_image (fun a _ b _ e => hinj e)]
      simp only [hm]
    _ ≤ ∑' a : ℕ, ‖jumpReadout N c (a + 1)‖ ^ 2 :=
      h.1.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ ≤ _ := h.2

private theorem prime_power_prefix_bound {N p K : ℕ} (hp : Nat.Prime p)
    (c : EuclideanSpace ℂ (Fin N))
    (support : ∀ i, c i ≠ 0 → ∃ b : ℕ, i.val + 1 = p ^ b)
    (hin : ∀ a < K, p ^ a ≤ N) :
    (∑ a : Fin K, ‖c (powerIndex hp a.val (hin a.val a.isLt)) /
          ((p ^ a.val : ℕ) : ℂ)‖ ^ 2) ≤
      (5 * (1 + 1 / (p : ℝ)) ^ 2) * ‖synthesis N c‖ ^ 2 := by
  let y (a : ℕ) := jumpReadout N c (p ^ a)
  let r : ℝ := 1 / (p : ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hre (a : ℕ) (hk : a < K) :
      c (powerIndex hp a (hin a hk)) / ((p ^ a : ℕ) : ℂ) =
        y a - (r : ℂ) * (if a = 0 then 0 else y (a - 1)) := by
    cases a with
    | zero => simp [y, jump_prime_zero hp c (hin 0 hk)]
    | succ n => simpa [y, r] using (jump_prime_succ hp c support n (hin (n + 1) hk)).symm
  calc
    _ = ∑ a ∈ range K, ‖y a - (r : ℂ) * (if a = 0 then 0 else y (a - 1))‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro a _
      rw [hre a.val a.isLt]
    _ ≤ (1+r)^2 * ∑ a ∈ range K, ‖y a‖ ^ 2 := sum_difference_norm_sq K y r hr
    _ ≤ (1+r)^2 * (5 * ‖synthesis N c‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (jump_subsequence_bound hp c K) (sq_nonneg _)
    _ = _ := by dsimp [r]; ring

private theorem prime_power_weighted_gram_lower_on_prefix {N p K : ℕ} (hp : Nat.Prime p)
    (c : EuclideanSpace ℂ (Fin N))
    (support : ∀ i, c i ≠ 0 → ∃ a < K, i.val + 1 = p ^ a)
    (hin : ∀ a < K, p ^ a ≤ N) :
    (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
      (5 * (1 + 1 / (p : ℝ)) ^ 2) * ‖synthesis N c‖ ^ 2 := by
  classical
  let f (a : Fin K) : Fin N := powerIndex hp a.val (hin _ a.isLt)
  let g (i : Fin N) : ℝ := ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2
  have hpow (a : Fin K) : (f a).val + 1 = p ^ a.val :=
    powerIndex_val_succ hp a.val (hin _ a.isLt)
  have hinj : Function.Injective f := by
    intro a b h
    apply Fin.ext
    apply (pow_right_strictMono₀ hp.one_lt).injective
    change p ^ a.val = p ^ b.val
    rw [← hpow a, ← hpow b, h]
  have hzero (i : Fin N) (hi : i ∉ Finset.univ.image f) : g i = 0 := by
    have hz : c i = 0 := by
      by_contra h
      obtain ⟨a, ha, hidx⟩ := support i h
      apply hi
      refine Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_univ _, ?_⟩
      have hf := hpow (⟨a, ha⟩ : Fin K)
      change (f ⟨a, ha⟩).val + 1 = p ^ a at hf
      apply Fin.ext
      omega
    simp [g, hz]
  change (∑ i, g i) ≤ _
  rw [← sum_subset (Finset.subset_univ (Finset.univ.image f))
    (fun i _ hi => hzero i hi), sum_image (fun a _ b _ h => hinj h)]
  simpa only [g, hpow, f] using prime_power_prefix_bound hp c
    (fun i hi => by
      obtain ⟨a, _, h⟩ := support i hi
      exact ⟨a, h⟩) hin

/-- Coercivity on the actual half-line synthesis of coefficients supported on powers of one prime. -/
theorem prime_power_weighted_gram_lower {N p : ℕ} (hp : Nat.Prime p)
    (c : EuclideanSpace ℂ (Fin N))
    (support : ∀ i, c i ≠ 0 → ∃ a : ℕ, i.val + 1 = p ^ a) :
    (∑ i : Fin N, ‖c i / ((i.val + 1 : ℕ) : ℂ)‖ ^ 2) ≤
      (5 * (1 + 1 / (p : ℝ)) ^ 2) * ‖synthesis N c‖ ^ 2 := by
  by_cases hN : N = 0
  · subst N
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  apply prime_power_weighted_gram_lower_on_prefix (K := Nat.log p N + 1) hp c
  · intro i hi
    obtain ⟨a, ha⟩ := support i hi
    have hpow : p ^ a ≤ N := by omega
    exact ⟨a, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hpow), ha⟩
  · intro a ha
    exact ((pow_right_strictMono₀ hp.one_lt).monotone (Nat.le_of_lt_succ ha)).trans
      (Nat.pow_log_le_self p hN)

end D5.S3.Observer.Hilbert.NymanPrimePowerGram
