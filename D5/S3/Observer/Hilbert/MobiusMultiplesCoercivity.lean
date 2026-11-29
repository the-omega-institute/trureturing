/- GID: D5/S3/Observer/Hilbert/MobiusMultiplesCoercivity
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/MobiusMultiplesCoercivity
   mirror-E: none(waiver:universal-arithmetic-inequality)
   anchors: []
   utility: none
   digest: Finite multiples inversion has a linear, harmonic-free weighted energy estimate. -/

module

public import OmegaBuild.Commands
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A linear weighted estimate for the finite upper-divisibility transform. -/

compile_only_with_mathlib

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.MobiusMultiplesCoercivity

open Finset
open scoped BigOperators ArithmeticFunction

/-- The sum of the coefficients at the positive multiples of `n` up to `N`. -/
@[expose] def multipleTransform (N : ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ (Ioc 0 N).filter (fun d => n ∣ d), b d

/-- The exact divisor weight in the finite weighted Möbius estimate. -/
@[expose] def mobiusDivisorWeight (d : ℕ) : ℝ :=
  ∑ n ∈ d.divisors, (n : ℝ) ^ 2 * ‖(ArithmeticFunction.moebius (d / n) : ℂ)‖ ^ 2

private theorem mobius_interval (N n r : ℕ) (hn : 0 < n) (hr : r ∈ Ioc 0 N) :
    (∑ d ∈ Ioc 0 N,
      if n ∣ d ∧ d ∣ r then (ArithmeticFunction.moebius (d / n) : ℂ) else 0) =
      if n = r then 1 else 0 := by
  by_cases hnr : n ∣ r
  · have hr0 : 0 < r := (mem_Ioc.mp hr).1
    have hq0 : 0 < r / n := Nat.div_pos (Nat.le_of_dvd hr0 hnr) hn
    have hsum :
        (∑ d ∈ (Ioc 0 N).filter (fun d => n ∣ d ∧ d ∣ r),
          (ArithmeticFunction.moebius (d / n) : ℂ)) =
        ∑ k ∈ (r / n).divisors, (ArithmeticFunction.moebius k : ℂ) := by
      apply sum_bij (fun d _ => d / n)
      · intro d hd
        have hnd := (mem_filter.mp hd).2.1
        have hdr := (mem_filter.mp hd).2.2
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div hnd hdr, hq0.ne'⟩
      · intro d hd e he hde
        have hnd := (mem_filter.mp hd).2.1
        have hne := (mem_filter.mp he).2.1
        calc
          d = n * (d / n) := (Nat.mul_div_cancel_left' hnd).symm
          _ = n * (e / n) := congrArg (n * ·) hde
          _ = e := Nat.mul_div_cancel_left' hne
      · intro k hk
        have hkr := (Nat.mem_divisors.mp hk).1
        have hk0 := Nat.pos_of_mem_divisors hk
        refine ⟨n * k, ?_, Nat.mul_div_cancel_left k hn⟩
        apply mem_filter.mpr
        refine ⟨mem_Ioc.mpr ⟨Nat.mul_pos hn hk0, ?_⟩, dvd_mul_right n k, ?_⟩
        · have hle : k ≤ r / n := Nat.le_of_dvd hq0 hkr
          have hm := Nat.mul_le_mul_left n hle
          rw [Nat.mul_div_cancel_left' hnr] at hm
          exact hm.trans (mem_Ioc.mp hr).2
        · have hm := Nat.mul_dvd_mul_left n hkr
          rwa [Nat.mul_div_cancel_left' hnr] at hm
      · intro d _
        rfl
    rw [← sum_filter, hsum]
    have hcancel := congrArg (fun f : ArithmeticFunction ℂ => f (r / n))
      (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
    rw [ArithmeticFunction.coe_mul_zeta_apply] at hcancel
    have heq : r / n = 1 ↔ n = r := by
      constructor
      · intro h
        have hm := Nat.mul_div_cancel_left' hnr
        rwa [h, mul_one] at hm
      · intro h
        subst r
        exact Nat.div_self hn
    simpa only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply, heq] using hcancel
  · have hne : n ≠ r := by intro h; subst r; exact hnr (dvd_refl _)
    rw [ite_eq_right hne]
    apply sum_eq_zero
    intro d _
    have hnot : ¬ (n ∣ d ∧ d ∣ r) := fun h => hnr (h.1.trans h.2)
    simp [hnot]

private theorem multiple_inversion (N : ℕ) (b : ℕ → ℂ) (n : ℕ)
    (hn : n ∈ Ioc 0 N) :
    b n = ∑ d ∈ (Ioc 0 N).filter (fun d => n ∣ d),
      (ArithmeticFunction.moebius (d / n) : ℂ) * multipleTransform N b d := by
  symm
  calc
    _ = ∑ d ∈ Ioc 0 N, ∑ r ∈ Ioc 0 N,
        if n ∣ d ∧ d ∣ r then
          (ArithmeticFunction.moebius (d / n) : ℂ) * b r else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases hnd : n ∣ d
      · simp only [hnd, ite_true, true_and, multipleTransform, sum_filter, mul_sum]
        apply sum_congr rfl
        intro r _
        split_ifs <;> simp
      · simp [hnd]
    _ = ∑ r ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N,
        if n ∣ d ∧ d ∣ r then
          (ArithmeticFunction.moebius (d / n) : ℂ) * b r else 0 := sum_comm
    _ = ∑ r ∈ Ioc 0 N, (if n = r then (1 : ℂ) else 0) * b r := by
      apply sum_congr rfl
      intro r hr
      calc
        _ = (∑ d ∈ Ioc 0 N,
            if n ∣ d ∧ d ∣ r then (ArithmeticFunction.moebius (d / n) : ℂ) else 0) * b r := by
          rw [sum_mul]
          apply sum_congr rfl
          intro d _
          split_ifs <;> simp
        _ = _ := by rw [mobius_interval N n r (mem_Ioc.mp hn).1 hr]
    _ = b n := by simp [ite_mul, hn]

private theorem coefficient_estimate (N : ℕ) (b : ℕ → ℂ) (n : ℕ)
    (hn : n ∈ Ioc 0 N) :
    (n : ℝ) ^ 3 * ‖b n‖ ^ 2 ≤
      (N : ℝ) * (n : ℝ) ^ 2 *
        ∑ d ∈ (Ioc 0 N).filter (fun d => n ∣ d),
          ‖(ArithmeticFunction.moebius (d / n) : ℂ)‖ ^ 2 *
            ‖multipleTransform N b d‖ ^ 2 := by
  let s := (Ioc 0 N).filter (fun d => n ∣ d)
  let a : ℕ → ℂ := fun d =>
    (ArithmeticFunction.moebius (d / n) : ℂ) * multipleTransform N b d
  have hinv : b n = ∑ d ∈ s, a d := multiple_inversion N b n hn
  have hnorm : ‖b n‖ ≤ ∑ d ∈ s, ‖a d‖ := by
    rw [hinv]
    exact norm_sum_le _ _
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun d => ‖a d‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hs0 : 0 ≤ ∑ d ∈ s, ‖a d‖ := sum_nonneg (fun _ _ => norm_nonneg _)
  have hbn : ‖b n‖ ^ 2 ≤ (s.card : ℝ) * ∑ d ∈ s, ‖a d‖ ^ 2 :=
    ((sq_le_sq₀ (norm_nonneg _) hs0).2 hnorm).trans hcs
  have hcard : s.card = N / n := Nat.Ioc_filter_dvd_card_eq_div N n
  rw [hcard] at hbn
  have hcount : (n : ℝ) * ((N / n : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (show n * (N / n) ≤ N by simpa [mul_comm] using Nat.div_mul_le_self N n)
  have hweight : (n : ℝ) ^ 3 * ((N / n : ℕ) : ℝ) ≤ (N : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hcount (sq_nonneg (n : ℝ))]
  calc
    _ ≤ (n : ℝ) ^ 3 * (((N / n : ℕ) : ℝ) * ∑ d ∈ s, ‖a d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbn (by positivity)
    _ ≤ ((N : ℝ) * (n : ℝ) ^ 2) * ∑ d ∈ s, ‖a d‖ ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hweight (by positivity)
    _ = _ := by simp only [a, Complex.norm_mul, mul_pow, s]

private theorem divisor_weight_sum (N d : ℕ) (hd : d ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,
      if n ∣ d then (n : ℝ) ^ 2 * ‖(ArithmeticFunction.moebius (d / n) : ℂ)‖ ^ 2 else 0) =
      mobiusDivisorWeight d := by
  have hsets : (Ioc 0 N).filter (fun n => n ∣ d) = d.divisors := by
    ext n
    simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨h.2, (mem_Ioc.mp hd).1.ne'⟩
    · intro h
      have hn0 := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h)
      exact ⟨⟨hn0, (Nat.le_of_dvd (mem_Ioc.mp hd).1 h.1).trans (mem_Ioc.mp hd).2⟩, h.1⟩
  rw [← sum_filter, hsets]
  rfl

/-- Finite inversion of the multiples transform controls the weighted
coefficient energy with a linear cutoff factor and the exact Möbius divisor weights. -/
theorem weighted_multiple_inversion (N : ℕ) (b : ℕ → ℂ) :
    (∑ n ∈ Ioc 0 N, (n : ℝ) ^ 3 * ‖b n‖ ^ 2) ≤
      (N : ℝ) * ∑ d ∈ Ioc 0 N,
        mobiusDivisorWeight d * ‖multipleTransform N b d‖ ^ 2 := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, (N : ℝ) * (n : ℝ) ^ 2 *
        ∑ d ∈ (Ioc 0 N).filter (fun d => n ∣ d),
          ‖(ArithmeticFunction.moebius (d / n) : ℂ)‖ ^ 2 *
            ‖multipleTransform N b d‖ ^ 2 := by
      apply sum_le_sum
      intro n hn
      exact coefficient_estimate N b n hn
    _ = (N : ℝ) * ∑ d ∈ Ioc 0 N,
        (∑ n ∈ Ioc 0 N,
          if n ∣ d then (n : ℝ) ^ 2 *
            ‖(ArithmeticFunction.moebius (d / n) : ℂ)‖ ^ 2 else 0) *
          ‖multipleTransform N b d‖ ^ 2 := by
      simp_rw [mul_assoc]
      rw [← mul_sum]
      congr 1
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_mul]
      apply sum_congr rfl
      intro n _
      split_ifs <;> ring
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro d hd
      rw [divisor_weight_sum N d hd]

end D5.S3.Observer.Hilbert.MobiusMultiplesCoercivity
