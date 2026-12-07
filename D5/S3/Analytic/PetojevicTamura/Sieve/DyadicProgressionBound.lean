/- GID: D5/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound
   generality: G
   mirror-B: D5/B/S3/Analytic/PetojevicTamura/Sieve/DyadicProgressionBound
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Dyadic Progression Bound. -/

module

public import D5.S3.Analytic.PetojevicTamura.CollatzAnalyticAssembly
public import D5.S3.Analytic.PetojevicTamura.Sieve.DyadicPrimeSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset Filter

namespace PetojevicTamura

private theorem odd_weight_le_count_mul_log {x : ℝ} (hx : 1 ≤ x) (n r : ℕ)
    (hr : r < 2 ^ n) :
    oddPrimeClassWeight ⌊x⌋₊ (2 ^ n) r ≤ Real.log x *
      (#{p ∈ (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p ≡ r [MOD 2 ^ n]) | p.Prime} : ℝ) := by
  classical
  let A := (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p % (2 ^ n) = r)
  have hclass : A = (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p ≡ r [MOD 2 ^ n]) := by
    ext p
    simp only [A, mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hr]
  have hodd : (Ioc 0 ⌊x⌋₊).filter (fun p ↦ p ≠ 2 ∧ p % (2 ^ n) = r) =
      A.filter (· ≠ 2) := by
    ext p
    simp only [A, mem_filter, and_assoc]
    exact and_congr_right fun _ ↦ and_comm
  have hsum : Real.log x * (#{p ∈ A | p.Prime} : ℝ) =
      ∑ _p ∈ A.filter Nat.Prime, Real.log x := by simp [mul_comm]
  rw [oddPrimeClassWeight, hodd, ← hclass, hsum]
  simp only [sum_filter]
  refine sum_le_sum (s := A) (N := ℝ) fun p hp ↦ ?_
  have hpX : (p : ℝ) ≤ x := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
    (Nat.floor_le (by linarith))
  by_cases hprime : p.Prime
  · rw [ite_eq_left hprime]
    by_cases htwo : p ≠ 2
    · rw [ite_eq_left htwo]
      simpa only [primeWeight, ite_eq_left hprime] using
        Real.log_le_log (by exact_mod_cast hprime.pos) hpX
    · rw [ite_eq_right htwo]
      exact Real.log_nonneg hx
  · simp [primeWeight, hprime]

/-- Explicit dyadic prime log-weight bound, uniform over all residues. -/
public theorem oddPrimeClassWeight_le_dyadic (x : ℝ) (hx : 2 ≤ x) (n r : ℕ)
    (hq : ((2 ^ n : ℕ) : ℝ) ≤ x ^ (1 / 3 : ℝ)) (hr : r < 2 ^ n) :
    oddPrimeClassWeight ⌊x⌋₊ (2 ^ n) r ≤ 222 * x / ((2 ^ n : ℕ) : ℝ) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  let q : ℝ := ((2 ^ n : ℕ) : ℝ)
  have hq0 : 0 < q := by dsimp [q]; positivity
  change q ≤ x ^ (1 / 3 : ℝ) at hq
  let z := ⌊x ^ (1 / 12 : ℝ)⌋₊
  have hroot1 : 1 ≤ x ^ (1 / 12 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hroot0 : 0 < x ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hz : 1 ≤ z := (Nat.one_le_floor_iff _).2 hroot1
  have hzle : (z : ℝ) ≤ x ^ (1 / 12 : ℝ) := Nat.floor_le hroot0.le
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogz : 0 < Real.log ((z : ℝ) + 1) :=
    Real.log_pos (by
      have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
      linarith)
  have hlogs : Real.log x ≤ 12 * Real.log ((z : ℝ) + 1) := by
    have hh := Real.log_le_log hroot0 (Nat.lt_floor_add_one (x ^ (1 / 12 : ℝ))).le
    rw [Real.log_rpow hx0] at hh
    linarith
  have hz4 : (z : ℝ) ^ 4 ≤ x ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (x ^ (1 / 12 : ℝ)) ^ (4 : ℕ) := pow_le_pow_left₀ (by positivity) hzle _
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
  have hz3 : (z : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
    hzle.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hlog3 : Real.log x ≤ 3 * x ^ (1 / 3 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (1 / 3 : ℝ))
    rw [Real.log_rpow hx0] at h
    linarith
  have hqbudget : x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) ≤ x / q := by
    rw [le_div_iff₀ hq0]
    calc
      _ ≤ (x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) * x ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = x := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
  have herr : Real.log x * ((z : ℝ) + (z : ℝ) ^ 4) ≤ 6 * (x / q) := by
    calc
      _ ≤ (3 * x ^ (1 / 3 : ℝ)) * (2 * x ^ (1 / 3 : ℝ)) :=
        mul_le_mul hlog3 (by linarith only [hz3, hz4]) (by positivity) (by positivity)
      _ = 6 * (x ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqbudget (by norm_num)
  have hmain : Real.log x * ((⌊x⌋₊ : ℝ) / q * (18 / Real.log ((z : ℝ) + 1))) ≤
      216 * (x / q) := by
    have hfloor : (⌊x⌋₊ : ℝ) / q ≤ x / q :=
      div_le_div_of_nonneg_right (Nat.floor_le hx0.le) hq0.le
    have hratio : Real.log x * (18 / Real.log ((z : ℝ) + 1)) ≤ 216 := by
      rw [← mul_div_assoc, div_le_iff₀ hlogz]
      linarith only [hlogs]
    calc
      _ = (Real.log x * (18 / Real.log ((z : ℝ) + 1))) * ((⌊x⌋₊ : ℝ) / q) := by ring
      _ ≤ _ := mul_le_mul hratio hfloor (by positivity) (by norm_num)
  have hcount := dyadic_prime_count_le ⌊x⌋₊ n r z hz
  change _ ≤ (z : ℝ) + (⌊x⌋₊ : ℝ) / q * (18 / Real.log ((z : ℝ) + 1)) +
    (z : ℝ) ^ 4 at hcount
  calc
    _ ≤ _ := odd_weight_le_count_mul_log hx1 n r hr
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount hlogx
    _ = Real.log x * ((⌊x⌋₊ : ℝ) / q * (18 / Real.log ((z : ℝ) + 1))) +
        Real.log x * ((z : ℝ) + (z : ℝ) ^ 4) := by ring
    _ ≤ 222 * x / q := by rw [mul_div_assoc]; linarith only [hmain, herr]

/-- The exact progression input used in Petojević–Tamura Problem 14.4. -/
public theorem dyadicProgressionPrimeWeightBound : DyadicProgressionPrimeWeightBound := by
  refine ⟨222, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx n _ hq r hr
  exact oddPrimeClassWeight_le_dyadic x hx n r hq hr

public theorem uniformComparison_of_selberg (hSelberg : SelbergSumBound) : UniformComparison :=
  uniformComparison_of_selberg_and_progressions hSelberg dyadicProgressionPrimeWeightBound

end PetojevicTamura
